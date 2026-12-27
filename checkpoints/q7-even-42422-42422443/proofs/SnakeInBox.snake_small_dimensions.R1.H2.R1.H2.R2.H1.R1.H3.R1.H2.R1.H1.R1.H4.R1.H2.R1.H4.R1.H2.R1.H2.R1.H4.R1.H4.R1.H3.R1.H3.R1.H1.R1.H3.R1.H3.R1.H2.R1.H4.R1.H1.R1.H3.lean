import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s24473 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6443188229) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 1035941170838765646) (lf 1384489) (lf 1384489)) (node (lf 5436448843) (lf 6493929535256949604372) (lf 5436448843) (lf 5436448843)) (lf 2040055)) (node (node (lf 11476770955) (lf 112155286831132) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 1044959917650018318) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311441649815) (lf 972868784883367974) (lf 119311441649815) (lf 119311441649815)) (lf 3514795)) (node (node (lf 10182728842672787832836) (lf 1134993975837982750) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1515689) (lf 124806381568048) (lf 1515689) (lf 1515689)) (lf 130307766132901) (lf 3522881)) (node (node (lf 1302559) (lf 918836583665762362) (lf 1302559) (lf 1302559)) (node (lf 4362575929) (lf 1153002877862707212) (lf 4362575929) (lf 4362575929)) (lf 1941709) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 1144052852877934716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 126450683084890) (lf 12416524453) (lf 12416524453)) (node (lf 44535523106831) (lf 6789095455934860443670) (lf 44535523106831) (lf 44535523106831)) (lf 136905775456441)) (node (node (lf 774698310208405636) (lf 1117004865827602460) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 140752723279892) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12691792317210438467608) (lf 999903582692556848) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3293455)) (node (node (lf 7895918115861830975622) (lf 9371981904228622581790) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126004373065261226) (lf 138003608993852) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 9076870068535266394278) (lf 3342673)) (node (node (lf 105014031999119) (lf 1035930175722487866) (lf 105014031999119) (lf 105014031999119)) (node (lf 125907840311491) (lf 1153024868095590412) (lf 125907840311491) (lf 125907840311491)) (lf 1958095) (lf 94567060045852))) (node (node (node (lf 1368199) (lf 918828887084204060) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 9298276032309361573990) (lf 12550758563) (lf 12550758563)) (node (lf 12396576851988690042896) (lf 7969849206241004863510) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2089211)) (node (node (lf 113811198828687) (lf 1144031961552699420) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879686289) (lf 1130506870898262042) (lf 11879686289) (lf 11879686289)) (node (lf 8389353549) (lf 140752388030520) (lf 8389353549) (lf 8389353549)) (lf 3244321)) (node (node (lf 14563877013) (lf 1026915279752134700) (lf 14563877013) (lf 14563877013)) (node (lf 12685107373) (lf 124807857963078) (lf 12685107373) (lf 12685107373)) (lf 893003) (lf 3539291)) (node (node (lf 6510092305) (lf 138546787336256) (lf 6510092305) (lf 6510092305)) (node (lf 8486430125394151096454) (lf 7969669057857863204878) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140753462198448) (lf 138546786828293))) (node (node (node (lf 1187973) (lf 95663954444316) (lf 1187973) (lf 1187973)) (node (lf 103915728511141) (lf 1044959917515800588) (lf 103915728511141) (lf 103915728511141)) (node (lf 14497235092) (lf 8560136011600552755226) (lf 14497235092) (lf 14497235092)) (lf 141304358953151)) (node (node (lf 9731956877) (lf 1135033558256893980) (lf 9731956877) (lf 9731956877)) (node (lf 16577405095) (lf 124805576261668) (lf 16577405095) (lf 16577405095)) (node (lf 1144036915261587614) (lf 140750239694910) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3260721)) (node (node (lf 102265185853586) (lf 927837187193028654) (lf 102265185853586) (lf 102265185853586)) (node (lf 12819325103) (lf 17181925598) (lf 12819325103) (lf 12819325103)) (lf 1958091) (lf 3457387)) (node (node (lf 10773348921001831055364) (lf 963882476886474828) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564270279) (lf 7969786151448175050766) (lf 14564270279) (lf 14564270279)) (lf 2056419) (lf 138547525812288)))) (node (node (node (node (lf 286739) (lf 138547525812314) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 9298194954321929224270) (lf 7046766631) (lf 7046766631)) (node (lf 5436448781) (lf 1153006176934510612) (lf 5436448781) (lf 5436448781)) (lf 16577781975)) (node (node (lf 13624270987) (lf 6442975260) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510351) (lf 1022401787740766228) (lf 97318524510351) (lf 97318524510351)) (node (lf 118211661586583) (lf 999900284157624368) (lf 118211661586583) (lf 118211661586583)) (lf 3211529)) (node (node (lf 10268876947) (lf 9298077834343338311710) (lf 10268876947) (lf 10268876947)) (node (lf 16711622809) (lf 1022420481854636088) (lf 16711622809) (lf 16711622809)) (lf 1062975421309026468) (lf 3260741)) (node (node (lf 2080563215) (lf 1035930175722225722) (lf 2080563215) (lf 2080563215)) (node (lf 1597507) (lf 7969687071156861091852) (lf 1597507) (lf 1597507)) (lf 16980484301) (lf 3539325))) (node (node (node (lf 565253) (lf 918821190502694940) (lf 565253) (lf 565253)) (node (lf 15637881001) (lf 1135032458745249882) (lf 15637881001) (lf 15637881001)) (node (lf 122609439694991) (lf 999883789738131478) (lf 122609439694991) (lf 122609439694991)) (lf 141303956054201)) (node (node (lf 1171471) (lf 113255738097692) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 1022424877619511318) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564384969) (lf 972874282441506864) (lf 14564384969) (lf 14564384969)) (lf 3227925)) (node (node (lf 3825410071) (lf 837764095133827116) (lf 3825410071) (lf 3825410071)) (node (lf 1126004372998013082) (lf 1022424880303865918) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 66527500754985) (lf 3490135)) (node (node (lf 855771350710796430) (lf 9298185936127558189114) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8412634141899923931268) (lf 122055186579468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040911023) (lf 112159246352412))) (node (node (node (lf 598023) (lf 94564442800156) (lf 598023) (lf 598023)) (node (lf 26941055131685) (lf 1022401787203895308) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 6936714446720102334490) (lf 1728595) (lf 1728595)) (lf 141304224653501)) (node (node (lf 7600842271574581174406) (lf 136347495645212) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12685090981) (lf 124804905173018) (lf 12685090981) (lf 12685090981)) (node (lf 6510190621) (lf 1153029269363392572) (lf 6510190621) (lf 6510190621)) (lf 3195173)) (node (node (lf 32437673631771) (lf 9298185928430976794668) (lf 32437673631771) (lf 32437673631771)) (node (lf 138551150198956) (lf 140754334302278) (lf 138551150198956) (lf 138551150198956)) (lf 909355) (lf 3318163)) (node (node (lf 10625756967207314882576) (lf 136347495694400) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 1646665) (lf 6493947546356924235790) (lf 1646665) (lf 1646665)) (lf 958563) (lf 139646903238684))) (node (node (node (lf 1253521) (lf 1144009971319816220) (lf 1253521) (lf 1253521)) (node (lf 103915460010125) (lf 1022399588314824718) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 999903581216161818) (lf 1761367) (lf 1761367)) (lf 9445881521099734106334)) (node (node (lf 1204243) (lf 1144052852273938460) (lf 1204243) (lf 1204243)) (node (lf 16577454231) (lf 1022424878693253158) (lf 16577454231) (lf 16577454231)) (node (lf 794705) (lf 140752388079678) (lf 794705) (lf 794705)) (lf 3227961)) (node (node (lf 1946378253) (lf 95663954804782) (lf 1946378253) (lf 1946378253)) (node (lf 140200551866543) (lf 6493893502061884063756) (lf 140200551866543) (lf 140200551866543)) (lf 2056395) (lf 3391859)) (node (node (lf 15369314469) (lf 1144026463994593356) (lf 15369314469) (lf 15369314469)) (node (lf 15638143177) (lf 7010609502809062080526) (lf 15638143177) (lf 15638143177)) (lf 8389599349) (lf 112159112298572)))) (node (node (node (node (lf 1138823) (lf 139646903238752) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 1035945568885276758) (lf 3825606697) (lf 3825606697)) (node (lf 130305886822541) (lf 6936768486617095995412) (lf 130305886822541) (lf 130305886822541)) (lf 66527500640313)) (node (node (lf 1155085) (lf 138546787123228) (lf 1155085) (lf 1155085)) (node (lf 105015240155279) (lf 1022418280415428628) (lf 105015240155279) (lf 105015240155279)) (node (lf 9076798002144061571270) (lf 7305757426680649449520) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326217)) (node (node (lf 10256524826167014998022) (lf 1144001175227154462) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 32439015923739) (lf 124806918438968) (lf 32439015923739) (lf 32439015923739)) (lf 108203214782563847118798886) (lf 3260743)) (node (node (lf 34636696870935) (lf 918836585008037946) (lf 34636696870935) (lf 34636696870935)) (node (lf 13624713411) (lf 6936768482219049484300) (lf 13624713411) (lf 13624713411)) (lf 8523735143) (lf 3441023))) (node (node (node (lf 1613957) (lf 1026907583170199580) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 1135032458745249888) (lf 3959808043) (lf 3959808043)) (node (lf 999912930287337614) (lf 6789194535126662774806) (lf 999912930287337614) (lf 999912930287337614)) (lf 1153058410315055288)) (node (node (lf 81605370723237347941498886) (lf 1117005965339246620) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11215841098488869093392) (lf 124809469149206) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711885001) (lf 140752387964976) (lf 16711885001) (lf 16711885001)) (lf 3162391)) (node (node (lf 5972893717) (lf 94564442964012) (lf 5972893717) (lf 5972893717)) (node (lf 68723839311931) (lf 140754334236734) (lf 68723839311931) (lf 68723839311931)) (lf 16712016103) (lf 3277145)) (node (node (lf 999903581552427150) (lf 112156226453568) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 56630687883331) (lf 7969660050658608447502) (lf 56630687883331) (lf 56630687883331)) (lf 17248936169) (lf 6442680325))) (node (node (node (lf 335897) (lf 1135001672419213340) (lf 335897) (lf 335897)) (node (lf 90673421238059478307651620) (lf 1022418279878557708) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728659) (lf 7010555466210603302938) (lf 1728659) (lf 1728659)) (lf 139105000063164)) (node (node (lf 139279) (lf 126450683084828) (lf 139279) (lf 139279)) (node (lf 12617973924) (lf 1044959918455324698) (lf 12617973924) (lf 12617973924)) (node (lf 1567320846488928284) (lf 122058407804988) (lf 1567320846488928284) (lf 1567320846488928284)) (lf 3211559)) (node (node (lf 50031738740763) (lf 918829986595995694) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956091) (lf 17181728848) (lf 69823350956091) (lf 69823350956091)) (lf 109412288176133264657432618) (lf 3424613)) (node (node (lf 2617548835) (lf 1144039658134208576) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 999883789201260558) (lf 7047028807) (lf 7047028807)) (lf 974931) (lf 1144008872278605868))) (node (node (node (lf 1646745) (lf 963872580610506780) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486540) (lf 1022413881966198798) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12618104419007622332438) (lf 999902482375606308) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 141304359002361)) (node (node (lf 10134659219) (lf 9371729702649489375262) (lf 10134659219) (lf 10134659219)) (node (lf 135252682408086) (lf 1044959919260631078) (lf 135252682408086) (lf 135252682408086)) (node (lf 1876195) (lf 122060286918736) (lf 1876195) (lf 1876195)) (lf 3359035)) (node (node (lf 4093878299) (lf 1135002771931267118) (lf 4093878299) (lf 4093878299)) (node (lf 17114325151) (lf 6493920523659648335884) (lf 17114325151) (lf 17114325151)) (lf 8389501029) (lf 3408249)) (node (node (lf 10846892702916925472774) (lf 1135019264605683788) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6107553867) (lf 1153025967741452302) (lf 6107553867) (lf 6107553867)) (lf 8121147495) (lf 1117004866834595916)))) (node (node (node (node (lf 1597579) (lf 1135032459483644004) (lf 1597579) (lf 1597579)) (node (lf 11879653543) (lf 9298194958719975735382) (lf 11879653543) (lf 11879653543)) (node (lf 129756131049612) (lf 999902481301864468) (lf 129756131049612) (lf 129756131049612)) (lf 13872496543862660726840)) (node (node (lf 95117487743115) (lf 112156226453532) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015105904783) (lf 1022425976996937748) (lf 105015105904783) (lf 105015105904783)) (node (lf 1777753) (lf 8560136023695180660784) (lf 1777753) (lf 1777753)) (lf 3162383)) (node (node (lf 14429659287) (lf 1134993975838244894) (lf 14429659287) (lf 14429659287)) (node (lf 105016045559979) (lf 1022421581634715708) (lf 105016045559979) (lf 105016045559979)) (lf 135805324288199) (lf 3211601)) (node (node (lf 122606218076311) (lf 102261024571450) (lf 122606218076311) (lf 122606218076311)) (node (lf 1613893) (lf 1153018271025725452) (lf 1613893) (lf 1613893)) (lf 8523735087) (lf 125353386082309))) (node (node (node (lf 319495) (lf 1144001175226662940) (lf 319495) (lf 319495)) (node (lf 11611234443) (lf 1144040757645852768) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092016033906830) (lf 1153018271696814102) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1040507)) (node (node (lf 96217938927759) (lf 117654187327516) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702701) (lf 1022408385213284378) (lf 11879702701) (lf 11879702701)) (node (lf 12765696388194831515674) (lf 855785089639366712) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293463)) (node (node (lf 10268893333) (lf 918828888426643500) (lf 10268893333) (lf 10268893333)) (node (lf 35738221912093) (lf 124809469526084) (lf 35738221912093) (lf 35738221912093)) (lf 16712016073) (lf 3391835)) (node (node (lf 6509797401) (lf 1117005965339246656) (lf 6509797401) (lf 6509797401)) (node (lf 118211393167559) (lf 6493929531958414721038) (lf 118211393167559) (lf 118211393167559)) (lf 17248886961) (lf 125353386082332))) (node (node (node (lf 1187975) (lf 918829986595848220) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 124803965648908) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564352149) (lf 7231970438291049119770) (lf 14564352149) (lf 14564352149)) (lf 1720444884832141374)) (node (node (lf 5435957261) (lf 1117018059967332380) (lf 5435957261) (lf 5435957261)) (node (lf 12819308711) (lf 1022418281489170468) (lf 12819308711) (lf 12819308711)) (node (lf 139652943757518) (lf 140752388063292) (lf 139652943757518) (lf 139652943757518)) (lf 3457325)) (node (node (lf 102815008776339) (lf 1116988373153087534) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576082975) (lf 140752723837016) (lf 34638576082975) (lf 34638576082975)) (lf 1941707) (lf 3457383)) (node (node (lf 1017906985415508131) (lf 1144050653250650176) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 5973352521) (lf 747675608838094862) (lf 5973352521) (lf 5973352521)) (lf 111830139851395718072385586) (lf 1026922978682372154))) (node (node (node (lf 1812045835) (lf 1035930175722176540) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994343) (lf 1022425976594284558) (lf 34637904994343) (lf 34637904994343)) (node (lf 122610110881991) (lf 1153018272770555942) (lf 122610110881991) (lf 122610110881991)) (lf 141304291885304)) (node (node (lf 14161207443) (lf 963857187447767070) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023593) (lf 855780692867924016) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876069) (lf 140752388292696) (lf 1876069) (lf 1876069)) (lf 3506491)) (node (node (lf 4093878285) (lf 9371981913024715604014) (lf 4093878285) (lf 4093878285)) (node (lf 4362592317) (lf 7305577262904345001996) (lf 4362592317) (lf 4362592317)) (lf 8389500973) (lf 3187075)) (node (node (lf 11745419427) (lf 9372081008709192351820) (lf 11745419427) (lf 11745419427)) (node (lf 13893198019) (lf 1153040261392826382) (lf 13893198019) (lf 13893198019)) (lf 7986798679) (lf 117656804655190))))) (node (node (node (node (node (lf 155655) (lf 6443188231) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 1117005965339394126) (lf 2751782949) (lf 2751782949)) (node (lf 5167996941) (lf 6125012668180596998164) (lf 5167996941) (lf 5167996941)) (lf 17114783975)) (node (node (lf 13624254603) (lf 113254932676636) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 140752723230734) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804250415255) (lf 6936804530807277813808) (lf 135804250415255) (lf 135804250415255)) (lf 3547567)) (node (node (lf 1243006692703223812) (lf 1144001175226941470) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1515673) (lf 1022435874480783408) (lf 1515673) (lf 1515673)) (lf 128108474179749) (lf 3547567)) (node (node (lf 2080595991) (lf 102260621705274) (lf 2080595991) (lf 2080595991)) (node (lf 4362575921) (lf 6493947545257412608012) (lf 4362575921) (lf 4362575921)) (lf 1941677) (lf 3441021))) (node (node (node (lf 106501) (lf 783713199668314140) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 136347495694426) (lf 15637749925) (lf 15637749925)) (node (lf 43435743043599) (lf 7010456384819777716246) (lf 43435743043599) (lf 43435743043599)) (lf 136905775325369)) (node (node (lf 918813498284261508) (lf 1135019264605519900) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 140754333892628) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12691900403601495359512) (lf 1153025970023153712) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3326223)) (node (node (lf 1253401) (lf 9372062969021915398174) (lf 1253401) (lf 1253401)) (node (lf 1126004373065261210) (lf 1044959920737026108) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 9076870067985174806694) (lf 3359063)) (node (node (lf 122606218043535) (lf 1116994970223116346) (lf 122606218043535) (lf 122606218043535)) (node (lf 15369543875) (lf 7969849200743446724620) (lf 15369543875) (lf 15369543875)) (lf 1958063) (lf 95666571690012))) (node (node (node (lf 1630343) (lf 927836086473162780) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 9372081023002843512934) (lf 12550758539) (lf 12550758539)) (node (lf 12396644407632502292496) (lf 1153025968278323222) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2056379)) (node (node (lf 6420178585566483398790) (lf 6443188252) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 797232803100295312) (lf 1022421579353014298) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107537437) (lf 7305766440476973973564) (lf 6107537437) (lf 6107537437)) (lf 3277089)) (node (node (lf 14564139161) (lf 1116987273641721900) (lf 14564139161) (lf 14564139161)) (node (lf 16980091067) (lf 1022435875957178438) (lf 16980091067) (lf 16980091067)) (lf 892971) (lf 3195229)) (node (node (lf 10625612833327407104016) (lf 139646433181760) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 8486466154191170060422) (lf 999881590177972238) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 140753462165680) (lf 138547391594524))) (node (node (node (lf 1253509) (lf 1026916379263352860) (lf 1253509) (lf 1253509)) (node (lf 97318390243469) (lf 140752723214348) (lf 97318390243469) (lf 97318390243469)) (node (lf 118761350267028) (lf 1153024869035114522) (lf 118761350267028) (lf 118761350267028)) (lf 141304358887647)) (node (node (lf 11879456911) (lf 1144040757645852700) (lf 11879456911) (lf 11879456911)) (node (lf 16577405079) (lf 1044959919126413348) (lf 16577405079) (lf 16577405079)) (node (lf 1144036915261587614) (lf 999917877283455038) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3309873)) (node (node (lf 102265185853578) (lf 9298086850338686091310) (lf 102265185853578) (lf 102265185853578)) (node (lf 12819325087) (lf 140753059471464) (lf 12819325087) (lf 12819325087)) (lf 1958059) (lf 3506539)) (node (node (lf 11611185315) (lf 112156629221452) (lf 11611185315) (lf 11611185315)) (node (lf 15638012103) (lf 1153018271159943182) (lf 15638012103) (lf 15638012103)) (lf 2056403) (lf 139646903238720)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353386082400) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 9298276019115222040654) (lf 3288670245) (lf 3288670245)) (node (lf 5167947789) (lf 747678907372978196) (lf 5167947789) (lf 5167947789)) (lf 2023655)) (node (node (lf 11476885643) (lf 125351036977180) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155303) (lf 1022407285298987028) (lf 105015240155303) (lf 105015240155303)) (node (lf 135804653068487) (lf 1153022671488221232) (lf 135804653068487) (lf 135804653068487)) (lf 3227913)) (node (node (lf 1220755) (lf 963857188119035934) (lf 1220755) (lf 1220755)) (node (lf 16711622809) (lf 1022421581366280248) (lf 16711622809) (lf 16711622809)) (lf 1892455) (lf 3342661)) (node (node (lf 4228112407) (lf 1116994970222854202) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 999883789067042828) (lf 4765294659) (lf 4765294659)) (lf 16980484269) (lf 3359103))) (node (node (node (lf 1155205) (lf 963857187447488540) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 1135043453861691482) (lf 1400875) (lf 1400875)) (node (lf 122609439662223) (lf 1153006177068728342) (lf 122609439662223) (lf 122609439662223)) (lf 136904835801273)) (node (node (lf 43433863667727) (lf 113256140750876) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 1022425977131155478) (lf 1450033) (lf 1450033)) (node (lf 16711885015) (lf 122057602498608) (lf 16711885015) (lf 16711885015)) (lf 3277077)) (node (node (lf 5972893719) (lf 8412553061706957799468) (lf 5972893719) (lf 5972893719)) (node (lf 1548349) (lf 1022425979815510078) (lf 1548349) (lf 1548349)) (lf 66527500738601) (lf 3178841)) (node (node (lf 999886538786652302) (lf 9372062984415078187066) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630279) (lf 140746884251660) (lf 1630279) (lf 1630279)) (lf 17114718415) (lf 117656804573212))) (node (node (node (lf 204817) (lf 1026915279751708700) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 1022407284762116108) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 747682205907861530) (lf 6107619411) (lf 6107619411)) (lf 140754468946156)) (node (node (lf 7600842271574514024582) (lf 138546787336220) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12685090965) (lf 1022435873004388378) (lf 12685090965) (lf 12685090965)) (node (lf 8389402653) (lf 999907981544439868) (lf 8389402653) (lf 8389402653)) (lf 3260709)) (node (node (lf 50029859676187) (lf 9372080991117006307372) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564735) (lf 124809065988176) (lf 1564735) (lf 1564735)) (lf 811083) (lf 3514795)) (node (node (lf 10625756967207314849808) (lf 138546787385408) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 4899528773) (lf 6936669404126758780942) (lf 4899528773) (lf 4899528773)) (lf 958547) (lf 139647037456412))) (node (node (node (lf 1384593) (lf 102258876825628) (lf 1384593) (lf 1384593)) (node (lf 130304812884109) (lf 1022401787338113038) (lf 130304812884109) (lf 130304812884109)) (node (lf 48934106488855) (lf 6936768495413189017636) (lf 48934106488855) (lf 48934106488855)) (lf 9445881521099734106302)) (node (node (lf 1543675923) (lf 774706003769131038) (lf 1543675923) (lf 1543675923)) (node (lf 16577257623) (lf 1022425978204897318) (lf 16577257623) (lf 16577257623)) (node (lf 6510288977) (lf 122058944675908) (lf 6510288977) (lf 6510288977)) (lf 3277113)) (node (node (lf 4093878299) (lf 1135002771931217966) (lf 4093878299) (lf 4093878299)) (node (lf 140200551866527) (lf 639588118269378572) (lf 140200551866527) (lf 140200551866527)) (lf 2056363) (lf 3424627)) (node (node (lf 15369347237) (lf 1026932871938179148) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 999902480899211278) (lf 1663051) (lf 1663051)) (lf 8121131109) (lf 112156629106695)))) (node (node (node (node (lf 1204359) (lf 139647037456480) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 1117010363385905238) (lf 7046832169) (lf 7046832169)) (node (lf 129756131049668) (lf 7010555462912068419604) (lf 129756131049668) (lf 129756131049668)) (lf 13872496543863466164312)) (node (node (lf 42334217805837) (lf 139646432968732) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403519221903) (lf 1022420479438716948) (lf 131403519221903) (lf 131403519221903)) (node (lf 9076798002144061571222) (lf 846773492338098224) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195149)) (node (node (lf 84023517438318590189256710) (lf 1026907583170740254) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178124558541550665770) (lf 1022435875017654328) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 108203214755541699262988326) (lf 3457359)) (node (node (lf 34636696838159) (lf 9150503897146556252218) (lf 34636696838159) (lf 34636696838159)) (node (lf 14161600707) (lf 7010555458514021908492) (lf 14161600707) (lf 14161600707)) (lf 7449927759) (lf 3473791))) (node (node (node (lf 1105927) (lf 1035914782559158300) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 1144039658134208608) (lf 11745468587) (lf 11745468587)) (node (lf 1071970524325265550) (lf 6936768487716607623190) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1121531562716496056)) (node (node (lf 81605370723245044590043142) (lf 1135020364117164060) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11215908654132681342992) (lf 1044959918186889238) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711884953) (lf 1153049059767681072) (lf 16711884953) (lf 16711884953)) (lf 3211543)) (node (node (lf 466969) (lf 1026915279751872556) (lf 466969) (lf 466969)) (node (lf 33539064438813) (lf 1022425980218163268) (lf 33539064438813) (lf 33539064438813)) (lf 16712016101) (lf 3293529)) (node (node (lf 4362330141) (lf 112156629106752) (lf 4362330141) (lf 4362330141)) (node (lf 56630687948871) (lf 999880490666328078) (lf 56630687948871) (lf 56630687948871)) (lf 17248936113) (lf 8926265372))) (node (node (node (lf 598041) (lf 1144008871808172060) (lf 598041) (lf 598041)) (node (lf 90673421238059478307651596) (lf 1022420478901846028) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430134467) (lf 792718202181648410) (lf 14430134467) (lf 14430134467)) (lf 2089087)) (node (node (lf 3288473615) (lf 136347495694364) (lf 3288473615) (lf 3288473615)) (node (lf 12617973908) (lf 140754333941786) (lf 12617973908) (lf 12617973908)) (node (lf 122609976598687) (lf 140750105477180) (lf 122609976598687) (lf 122609976598687)) (lf 3227943)) (node (node (lf 50031738707987) (lf 927837185984954414) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356146207) (lf 17181925456) (lf 35738356146207) (lf 35738356146207)) (lf 1958125) (lf 3457381)) (node (node (lf 11208532131) (lf 1117019159478976576) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 1153006176531857422) (lf 5436416069) (lf 5436416069)) (lf 974899) (lf 1116988373152940039))) (node (node (node (lf 1646761) (lf 102260621656092) (lf 1646761) (lf 1646761)) (node (lf 8707709974640019669132) (lf 1022418280012775438) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610110882003) (lf 1153024869706203172) (lf 122610110882003) (lf 122610110882003)) (lf 17249067261)) (node (node (lf 10403094675) (lf 837756396404949022) (lf 10403094675) (lf 10403094675)) (node (lf 135252279607446) (lf 1022418282294476848) (lf 135252279607446) (lf 135252279607446)) (node (lf 1892579) (lf 1044953867785797712) (lf 1892579) (lf 1892579)) (lf 3391803)) (node (node (lf 1946329101) (lf 1144009971320225838) (lf 1946329101) (lf 1946329101)) (node (lf 140200551768223) (lf 6789068428839538032652) (lf 140200551768223) (lf 140200551768223)) (lf 7315693645) (lf 3424633)) (node (node (lf 10847144904496058220550) (lf 1144026463994642508) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893214411) (lf 7969885230639977381902) (lf 13893214411) (lf 13893214411)) (lf 8121147479) (lf 1135019265209892940)))) (node (node (node (node (lf 1335443) (lf 1144039658604183652) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 9298276023513268551766) (lf 12416524455) (lf 12416524455)) (node (lf 1062962225558880396) (lf 1153024868632461332) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 13872496542763149099064)) (node (node (lf 112709673787531) (lf 112156629106716) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015105872015) (lf 124804502519828) (lf 105015105872015) (lf 105015105872015)) (node (lf 66526963769431) (lf 1153024870511509552) (lf 66526963769431) (lf 66526963769431)) (lf 3211535)) (node (node (lf 10671546515) (lf 1144001175227203614) (lf 10671546515) (lf 10671546515)) (node (lf 105016045559963) (lf 1022424880169648188) (lf 105016045559963) (lf 105016045559963)) (lf 135805324288167) (lf 3244369)) (node (node (lf 105014032031887) (lf 1135009369000984634) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953832472922519257092) (lf 7010591487311040937996) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7449731119) (lf 126452897726469))) (node (node (node (lf 581639) (lf 783720896249823260) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 1135043453861691488) (lf 11745452195) (lf 11745452195)) (node (lf 53331750412365) (lf 999902481436082198) (lf 53331750412365) (lf 53331750412365)) (lf 1007707)) (node (node (lf 113810124972175) (lf 1026938369496236060) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702697) (lf 1022413882771505178) (lf 11879702697) (lf 11879702697)) (node (lf 6510305357) (lf 7969849224932702535736) (lf 6510305357) (lf 6510305357)) (lf 3277083)) (node (node (lf 12416393367) (lf 9371864818334892130348) (lf 12416393367) (lf 12416393367)) (node (lf 68723839311917) (lf 1044959921273897028) (lf 68723839311917) (lf 68723839311917)) (lf 16712016041) (lf 3440987)) (node (node (lf 4362313745) (lf 117654187327552) (lf 4362313745) (lf 4362313745)) (node (lf 127007486173379) (lf 7010438366023221690382) (lf 127007486173379) (lf 127007486173379)) (lf 140753462198504) (lf 126452897726492))) (node (node (node (lf 1253511) (lf 927837185984806940) (lf 1253511) (lf 1253511)) (node (lf 103915460059301) (lf 1022435872064864268) (lf 103915460059301) (lf 103915460059301)) (node (lf 14161584277) (lf 7305757414586021543962) (lf 14161584277) (lf 14161584277)) (lf 1720444884832075838)) (node (node (lf 401425) (lf 1135032458745249820) (lf 401425) (lf 401425)) (node (lf 12819308695) (lf 1022420480512458788) (lf 12819308695) (lf 12819308695)) (node (lf 122609909481630) (lf 1153049060572987452) (lf 122609909481630) (lf 122609909481630)) (lf 3457327)) (node (node (lf 102815008776331) (lf 1135002771931004974) (lf 102815008776331) (lf 102815008776331)) (node (lf 69823216705583) (lf 140754334449752) (lf 69823216705583) (lf 69823216705583)) (lf 1941675) (lf 3309929)) (node (node (lf 1351717) (lf 1144052852273938496) (lf 1351717) (lf 1351717)) (node (lf 7047094345) (lf 7969741115451901263886) (lf 7047094345) (lf 7047094345)) (lf 2056439) (lf 125353251864640))) (node (node (node (lf 1812062219) (lf 1116994970222805020) (lf 1812062219) (lf 1812062219)) (node (lf 26941189316623) (lf 124804099866638) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804653084887) (lf 1153022670817132582) (lf 135804653084887) (lf 135804653084887)) (lf 3195139)) (node (node (lf 14161240211) (lf 86867458916382) (lf 14161240211) (lf 14161240211)) (node (lf 1405158271937216536) (lf 1022421580829409328) (lf 1405158271937216536) (lf 1405158271937216536)) (lf 57731139018789) (lf 3522875)) (node (node (lf 237581) (lf 9298276001523035996206) (lf 237581) (lf 237581)) (node (lf 35738356228145) (lf 666609716033650700) (lf 35738356228145) (lf 35738356228145)) (lf 7315497005) (lf 3219847)) (node (node (lf 15503515811) (lf 113256140849230) (lf 15503515811) (lf 15503515811)) (node (lf 13893197963) (lf 140752387686414) (lf 13893197963) (lf 13893197963)) (lf 17114800375) (lf 1026938371845161046))))) (node (node (node (node (node (lf 155659) (lf 9060483162) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 1135020364117311566) (lf 3288670247) (lf 3288670247)) (node (lf 5436448837) (lf 6936669407425293664276) (lf 5436448837) (lf 5436448837)) (lf 17114783959)) (node (node (lf 10403045515) (lf 117653516058652) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943849737030778894) (lf 140754333843470) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609976631495) (lf 828759093828583472) (lf 122609976631495) (lf 122609976631495)) (lf 3383707)) (node (node (lf 1243008891726479364) (lf 918821191442595870) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 2039993) (lf 1044959919931719728) (lf 2039993) (lf 2039993)) (lf 1062977070778040516) (lf 3195205)) (node (node (lf 2080595983) (lf 102261024358458) (lf 2080595983) (lf 2080595983)) (node (lf 4362543153) (lf 6789095450437302304780) (lf 4362543153) (lf 4362543153)) (lf 15906676941) (lf 3473789))) (node (node (node (lf 172037) (lf 837756396002066460) (lf 172037) (lf 172037)) (node (lf 12416589993) (lf 138546787385434) (lf 12416589993) (lf 12416589993)) (node (lf 12322920481182758551622) (lf 693636811356061718) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 141303956185305)) (node (node (lf 918828891447050372) (lf 1144026463994478620) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715651726) (lf 1022401787874983958) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103972048137830297584074776) (lf 1153029268558086192) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3178773)) (node (node (lf 1677910037) (lf 9372080983420424912926) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150619963546) (lf 140752723607612) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1908841) (lf 3424599)) (node (node (lf 122608365592727) (lf 1135009369001033786) (lf 122608365592727) (lf 122608365592727)) (node (lf 13758963909) (lf 999906878811570188) (lf 13758963909) (lf 13758963909)) (lf 17114718439) (lf 102263641554972))) (node (node (node (lf 204807) (lf 963864884028997660) (lf 204807) (lf 204807)) (node (lf 6862972516324592599178) (lf 1022398488668962828) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396644407632502259728) (lf 140752387751958) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2072701)) (node (node (lf 7600770206283894702214) (lf 125351037190172) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3959840803) (lf 1022424877887946778) (lf 3959840803) (lf 3959840803)) (node (lf 8389353501) (lf 7969849227131725791292) (lf 8389353501) (lf 8389353501)) (lf 3326241)) (node (node (lf 972878684850667668) (lf 1135001672419639340) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 139100906021037) (lf 124809469542470) (lf 139100906021037) (lf 139100906021037)) (lf 909411) (lf 3244381)) (node (node (lf 10625756948515482959888) (lf 125351037239360) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 8486466157489772093574) (lf 8559964868217642598414) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 140753327947952) (lf 138546786828295))) (node (node (node (lf 1384581) (lf 1116988373152940060) (lf 1384581) (lf 1384581)) (node (lf 103915728511117) (lf 140754333827084) (lf 103915728511117) (lf 103915728511117)) (node (lf 14094467220) (lf 855768596964950042) (lf 14094467220) (lf 14094467220)) (lf 141304358756543)) (node (node (lf 11879456909) (lf 1135043453861691420) (lf 11879456909) (lf 11879456909)) (node (lf 12819161239) (lf 1022413883576811558) (lf 12819161239) (lf 12819161239)) (node (lf 6510288977) (lf 8560262132181328658494) (lf 6510288977) (lf 6510288977)) (lf 3178809)) (node (node (lf 102264984453258) (lf 963865984212058158) (lf 102264984453258) (lf 102264984453258)) (node (lf 17114325179) (lf 140754334580840) (lf 17114325179) (lf 17114325179)) (lf 1859787) (lf 3285391)) (node (node (lf 15369281699) (lf 1117004865827717196) (lf 15369281699) (lf 15369281699)) (node (lf 14564270277) (lf 828740402130911246) (lf 14564270277) (lf 14564270277)) (lf 1859795) (lf 139647037456448)))) (node (node (node (node (lf 1138821) (lf 126452897726560) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 117654187360342) (lf 3825541157) (lf 3825541157)) (node (lf 7315496973) (lf 7969741118750436147220) (lf 7315496973) (lf 7315496973)) (lf 2023639)) (node (node (lf 13624369291) (lf 126450682822684) (lf 13624369291) (lf 13624369291)) (node (lf 97318524477583) (lf 1022408384810631188) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609976533143) (lf 7010609521500759752752) (lf 122609976533143) (lf 122609976533143)) (lf 3260681)) (node (node (lf 1253525) (lf 86867861782558) (lf 1253525) (lf 1253525)) (node (lf 1531963) (lf 1022424879901212728) (lf 1531963) (lf 1531963)) (lf 57731273252903) (lf 3162439)) (node (node (lf 4228112399) (lf 1135009369000771642) (lf 4228112399) (lf 4228112399)) (node (lf 5033746499) (lf 1153006176397639692) (lf 5033746499) (lf 5033746499)) (lf 15906480301) (lf 3383707))) (node (node (node (lf 1220741) (lf 86867458637852) (lf 1220741) (lf 1220741)) (node (lf 3154485291) (lf 1144052852273938522) (lf 3154485291) (lf 3154485291)) (node (lf 131406606491791) (lf 7305658333195195957270) (lf 131406606491791) (lf 131406606491791)) (lf 1153058410315186392)) (node (node (lf 81604190059559036492267526) (lf 1026933971449659420) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35737416622125) (lf 124804636737558) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564384921) (lf 140749300170800) (lf 14564384921) (lf 14564384921)) (lf 3293461)) (node (node (lf 204821) (lf 9297996777246626889772) (lf 204821) (lf 204821)) (node (lf 35738222026797) (lf 138003609010238) (lf 35738222026797) (lf 35738222026797)) (lf 13282196222757367775272) (lf 3211609)) (node (node (lf 999903581552459926) (lf 9372080998813587701818) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56630687899719) (lf 140752387670028) (lf 56630687899719) (lf 56630687899719)) (lf 17114718383) (lf 8926216220))) (node (node (node (lf 335889) (lf 1035922479140667420) (lf 335889) (lf 335889)) (node (lf 33538124849165) (lf 1022408384273760268) (lf 33538124849165) (lf 33538124849165)) (node (lf 1761491) (lf 7969741122048971030554) (lf 1761491) (lf 1761491)) (lf 1153060609606910140)) (node (node (lf 1187857) (lf 139646433181724) (lf 1187857) (lf 1187857)) (node (lf 12416491669) (lf 124809469181978) (lf 12416491669) (lf 12416491669)) (node (lf 8389238813) (lf 1153030368875036732) (lf 8389238813) (lf 8389238813)) (lf 3309861)) (node (node (lf 32437539397643) (lf 837765194242801710) (lf 32437539397643) (lf 32437539397643)) (node (lf 35738356244527) (lf 15235530832) (lf 35738356244527) (lf 35738356244527)) (lf 811051) (lf 3375461)) (node (node (lf 10625756967207180632080) (lf 139646433230912) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 5436416071) (lf 7010456380421731205134) (lf 5436416071) (lf 5436416071)) (lf 958515) (lf 86870478815262))) (node (node (node (lf 1646737) (lf 918836583665713180) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486564) (lf 1022407284896333838) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12618104419557713788998) (lf 792723699739787300) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 9445881521099733975230)) (node (node (lf 1812111379) (lf 9371720695450234617886) (lf 1812111379) (lf 1812111379)) (node (lf 104465954029718) (lf 124805710479398) (lf 104465954029718) (lf 104465954029718)) (node (lf 827491) (lf 140750642348100) (lf 827491) (lf 827491)) (lf 3309881)) (node (node (lf 237595) (lf 1144009971320176686) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 5534689831825006821388) (lf 12819226783) (lf 12819226783)) (lf 1663147) (lf 3252619)) (node (node (lf 8412490009117514285188) (lf 1035940071327137868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107537483) (lf 1153024868229808142) (lf 6107537483) (lf 6107537483)) (lf 8389566565) (lf 1026932874287022156)))) (node (node (node (node (lf 1204363) (lf 1035953267681312868) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 1135024762163822678) (lf 7046897705) (lf 7046897705)) (node (lf 112713499443340) (lf 1153018271562596372) (lf 112713499443340) (lf 112713499443340)) (lf 13872496543863466164280)) (node (node (lf 80999653353768227677749252) (lf 927853678659469340) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015105904807) (lf 1022421578950361108) (lf 105015105904807) (lf 105015105904807)) (node (lf 9076770979996205891734) (lf 7969840213335401267248) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244301)) (node (node (lf 10256777027746147745798) (lf 1035914782559698974) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124558541550665754) (lf 1044959920468590648) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 108203214782563297027211302) (lf 3490127)) (node (node (lf 87421577519247) (lf 927843784262795322) (lf 87421577519247) (lf 87421577519247)) (node (lf 14161633475) (lf 792710505600253964) (lf 14161633475) (lf 14161633475)) (lf 7449927727) (lf 3506559))) (node (node (node (lf 122887) (lf 1116979577059786780) (lf 122887) (lf 122887)) (node (lf 11611234467) (lf 1117019159478976608) (lf 11611234467) (lf 11611234467)) (node (lf 1071978770998050958) (lf 7010555464011580047382) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2056315)) (node (node (lf 87420906365067) (lf 1144027563506122780) (lf 87420906365067) (lf 87420906365067)) (node (lf 11215908654132681310224) (lf 140754333909014) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1117012018962432152) (lf 999902483717783608) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3227927)) (node (node (lf 729113) (lf 1135001672419377196) (lf 729113) (lf 729113)) (node (lf 68723570860077) (lf 124807723745348) (lf 68723570860077) (lf 68723570860077)) (lf 15638241481) (lf 3342681)) (node (node (lf 6509813789) (lf 1144026463994478656) (lf 6509813789) (lf 6509813789)) (node (lf 98530627489893313900199942) (lf 5682272792713718054926) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 17248919785) (lf 6442680327))) (node (node (node (lf 598057) (lf 837765192095219740) (lf 598057) (lf 598057)) (node (lf 90673421238059478307602444) (lf 1022424876948422668) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430134419) (lf 1153018271965249562) (lf 14430134419) (lf 14430134419)) (lf 1720444884832141422)) (node (node (lf 5435957263) (lf 138546787385372) (lf 5435957263) (lf 5435957263)) (node (lf 12349374612) (lf 1022408385884373028) (lf 12349374612) (lf 12349374612)) (node (lf 140202699579551) (lf 999917877149237308) (lf 140202699579551) (lf 140202699579551)) (lf 3309863)) (node (node (lf 50031738707979) (lf 95663551938606) (lf 50031738707979) (lf 50031738707979)) (node (lf 69823350956079) (lf 124809469689944) (lf 69823350956079) (lf 69823350956079)) (lf 1941731) (lf 3359079)) (node (node (lf 11476967587) (lf 1135033558256894016) (lf 11476967587) (lf 11476967587)) (node (lf 5973286981) (lf 6125057700878335901710) (lf 5973286981) (lf 5973286981)) (lf 811059) (lf 102263641866298))) (node (node (node (lf 7379454317793767374980) (lf 102261024309276) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 1022420479036063758) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311441748167) (lf 6936768496512700645414) (lf 119311441748167) (lf 119311441748167)) (lf 17249067257)) (node (node (lf 14161191059) (lf 837756398552432670) (lf 14161191059) (lf 14161191059)) (node (lf 135252682260630) (lf 1022420481317765168) (lf 135252682260630) (lf 135252682260630)) (node (lf 1859779) (lf 140751984590928) (lf 1859779) (lf 1859779)) (lf 3440955)) (node (node (lf 4093878293) (lf 9371972905825460846638) (lf 4093878293) (lf 4093878293)) (node (lf 1144019321196232862) (lf 6936642381429482881036) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 7315693613) (lf 3449251)) (node (node (lf 11745435815) (lf 9371981929517390020684) (lf 11745435815) (lf 11745435815)) (node (lf 13758980291) (lf 1153030365788028942) (lf 13758980291) (lf 13758980291)) (lf 8523800679) (lf 963883579015348302)))) (node (node (node (node (lf 1597587) (lf 1144039658738401380) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 9372081014206750490710) (lf 15637749927) (lf 15637749927)) (node (lf 129756131000460) (lf 140752387735572) (lf 129756131000460) (lf 129756131000460)) (lf 141303956299993)) (node (node (lf 112711552835723) (lf 1026932871938015260) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384938639) (lf 124809469132820) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526426882121) (lf 855780691592855600) (lf 66526426882121) (lf 66526426882121)) (lf 3244303)) (node (node (lf 14429642899) (lf 9371972897029367824414) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 1022425979681292348) (lf 103916399583387) (lf 103916399583387)) (lf 128108608413863) (lf 3260753)) (node (node (lf 122606218076303) (lf 1144016568389943354) (lf 122606218076303) (lf 122606218076303)) (node (lf 97926681079912863791333380) (lf 7969822179145682452492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1958119) (lf 86870478536732))) (node (node (node (lf 1171591) (lf 837764092583575580) (lf 1171591) (lf 1171591)) (node (lf 12550791339) (lf 1144050653250650208) (lf 12550791339) (lf 12550791339)) (node (lf 12396644407632502292552) (lf 1153024868766679062) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 1007675)) (node (node (lf 113810124955787) (lf 1117010363385823260) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879702673) (lf 1022418280818081818) (lf 11879702673) (lf 11879702673)) (node (lf 8389402715) (lf 999903583229427768) (lf 8389402715) (lf 8389402715)) (lf 3178785)) (node (node (lf 14563877015) (lf 963864884700430380) (lf 14563877015) (lf 14563877015)) (node (lf 68723839311901) (lf 140752723673156) (lf 68723839311901) (lf 68723839311901)) (lf 9150634525732254580904) (lf 3473755)) (node (node (lf 6510092317) (lf 6443188288) (lf 6510092317) (lf 6510092317)) (node (lf 127008023109831) (lf 7305586271203111387150) (lf 127008023109831) (lf 127008023109831)) (lf 1153052362330144944) (lf 136347495137287))) (node (node (node (lf 1384583) (lf 963865983540641820) (lf 1384583) (lf 1384583)) (node (lf 95119232770189) (lf 122055186735116) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564237461) (lf 846761397710192666) (lf 14564237461) (lf 14564237461)) (lf 14093884496544902529086)) (node (node (lf 663569) (lf 1144039658134208540) (lf 663569) (lf 663569)) (node (lf 16577454265) (lf 1022424878559035428) (lf 16577454265) (lf 16577454265)) (node (lf 139652943757470) (lf 972881979022901310) (lf 139652943757470) (lf 139652943757470)) (lf 3178801)) (node (node (lf 837756402512576650) (lf 918829987535618094) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705567) (lf 127558584352872) (lf 69823216705567) (lf 69823216705567)) (lf 1958115) (lf 3359083)) (node (node (lf 10773096719422698307588) (lf 927853679867445324) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7047159881) (lf 1153012773601722382) (lf 7047159881) (lf 7047159881)) (lf 2023651) (lf 125353386082368))) (node (node (node (lf 9597722763) (lf 1135009369000722460) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 1022435872199081998) (lf 34637904994319) (lf 34637904994319)) (node (lf 122610110881943) (lf 7010609516003201613862) (lf 122610110881943) (lf 122610110881943)) (lf 3260675)) (node (node (lf 945840594210685075) (lf 86867861569566) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1405189058262794264) (lf 1022424879364341808) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 107598678076773038304280644) (lf 3350935)) (node (node (lf 499741) (lf 9372062977818008420398) (lf 499741) (lf 499741)) (node (lf 4362592313) (lf 999880490532110348) (lf 4362592313) (lf 4362592313)) (lf 1941733) (lf 3375485)) (node (node (lf 15503581351) (lf 1135020364117262414) (lf 15503581351) (lf 15503581351)) (node (lf 927853687049044106) (lf 1153049057485979662) (lf 927853687049044106) (lf 927853687049044106)) (lf 16712130791) (lf 1035945571099918422))))) (node (node (node (node (node (lf 548875) (lf 136347495645191) (lf 548875) (lf 548875)) (node (lf 3825541159) (lf 1144027563506270286) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 999883789603913748) (lf 44535388872717) (lf 44535388872717)) (lf 2089207)) (node (node (lf 11476787339) (lf 6040322076) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155307) (lf 1022399588717477908) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609976631447) (lf 7969822198936891752496) (lf 122609976631447) (lf 122609976631447)) (lf 3178761)) (node (node (lf 1243008891927830532) (lf 918821191845249054) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 16711622825) (lf 140754334122032) (lf 16711622825) (lf 16711622825)) (lf 1062977070778040484) (lf 3227973)) (node (node (lf 4228112411) (lf 1026922976333267002) (lf 4228112411) (lf 4228112411)) (node (lf 11806208975238779568176) (lf 6936669403027247153164) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15906676909) (lf 3506557))) (node (node (node (lf 303109) (lf 86865713807388) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 139646433230938) (lf 15637815465) (lf 15637815465)) (node (lf 12322920480632667160590) (lf 7969687076654419230742) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 141303956185273)) (node (node (lf 918828891648401540) (lf 963883575726948380) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715618958) (lf 1022407285433204758) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12691900407449987383320) (lf 1153030368069730352) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3195157)) (node (node (lf 204823) (lf 837764092986343468) (lf 204823) (lf 204823)) (node (lf 1126003273486385306) (lf 140754334220348) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 66527500755045) (lf 3473751)) (node (node (lf 122608365592719) (lf 1144016568389992506) (lf 122608365592719) (lf 122608365592719)) (node (lf 15369609413) (lf 1153029266142167052) (lf 15369609413) (lf 15369609413)) (lf 16040911055) (lf 9060220956))) (node (node (node (lf 335879) (lf 94564040146972) (lf 335879) (lf 335879)) (node (lf 1417261) (lf 1022399588180606988) (lf 1417261) (lf 1417261)) (node (lf 12396644407632368042000) (lf 6125057707475405668378) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 14020088513050675347516)) (node (node (lf 7600842263877932630150) (lf 126450683035676) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959840787) (lf 1022425977399590938) (lf 3959840787) (lf 3959840787)) (node (lf 8389402701) (lf 1153025970828460092) (lf 8389402701) (lf 8389402701)) (lf 3178789)) (node (node (lf 1269787) (lf 1144008871808598060) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 1044959921408114758) (lf 16980091053) (lf 16980091053)) (lf 909387) (lf 3277149)) (node (node (lf 10625756967207314882584) (lf 126450683084864) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 8486466157489704943750) (lf 1153003977508569102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 974965) (lf 138547525812252))) (node (node (node (lf 1646725) (lf 1135002771930857500) (lf 1646725) (lf 1646725)) (node (lf 130304007577741) (lf 1022398488803180558) (lf 130304007577741) (lf 130304007577741)) (node (lf 14497120404) (lf 7969849208440028119066) (lf 14497120404) (lf 14497120404)) (lf 140204310257855)) (node (node (lf 96766755192972) (lf 1144050653250650140) (lf 96766755192972) (lf 96766755192972)) (node (lf 16577454247) (lf 1022420480646676518) (lf 16577454247) (lf 16577454247)) (node (lf 794713) (lf 1153040264614051902) (lf 794713) (lf 794713)) (lf 3211577)) (node (node (lf 1946378261) (lf 9298122879135705120814) (lf 1946378261) (lf 1946378261)) (node (lf 105015911243935) (lf 5460875833932270125068) (lf 105015911243935) (lf 105015911243935)) (lf 1859755) (lf 3482023)) (node (node (lf 11611218085) (lf 1135019264605634636) (lf 11611218085) (lf 11611218085)) (node (lf 15638012101) (lf 1153022669206519822) (lf 15638012101) (lf 15638012101)) (lf 137455464104146) (lf 112159112249420)))) (node (node (node (node (lf 1204357) (lf 138547525812320) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 1135024762163773526) (lf 7046766629) (lf 7046766629)) (node (lf 112713566560397) (lf 6789194534027151147028) (lf 112713566560397) (lf 112713566560397)) (lf 2039929)) (node (node (lf 7453250302387237781643) (lf 136347495432220) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403519221927) (lf 1022413882368851988) (lf 131403519221927) (lf 131403519221927)) (node (lf 135804116066455) (lf 7231970450385677025328) (lf 135804116066455) (lf 135804116066455)) (lf 3293449)) (node (node (lf 1237015) (lf 1134993975838195742) (lf 1237015) (lf 1237015)) (node (lf 34638710399003) (lf 1022425979412856888) (lf 34638710399003) (lf 34638710399003)) (lf 108203214782563847118798918) (lf 3211591)) (node (node (lf 17044242358287) (lf 1144016568389730362) (lf 17044242358287) (lf 17044242358287)) (node (lf 13356277955) (lf 7231862344203410636812) (lf 13356277955) (lf 13356277955)) (lf 1957999) (lf 3408255))) (node (node (node (lf 1351813) (lf 86867861291036) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 1117018059967332448) (lf 3959791659) (lf 3959791659)) (node (lf 1071978770998051014) (lf 7969741119849947774998) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1153058410315186360)) (node (node (lf 81605370651179753903570950) (lf 1035941170838618140) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 35737416605713) (lf 1022435872735952918) (lf 35737416605713) (lf 35737416605713)) (node (lf 136903762043033) (lf 1153040263674527792) (lf 136903762043033) (lf 136903762043033)) (lf 3326229)) (node (node (lf 3825410069) (lf 9371783753541599313964) (lf 3825410069) (lf 3825410069)) (node (lf 35738222026781) (lf 1044959920871243838) (lf 35738222026781) (lf 35738222026781)) (lf 15638257893) (lf 3227993)) (node (node (lf 999903581552459918) (lf 963882476215304256) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 47834057990211) (lf 5534689832924518449166) (lf 47834057990211) (lf 47834057990211)) (lf 16040714415) (lf 9060433948))) (node (node (node (lf 598033) (lf 1116987273641295900) (lf 598033) (lf 598033)) (node (lf 90671650296583557193433100) (lf 1022413881831981068) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1728707) (lf 6936768489915630878746) (lf 1728707) (lf 1728707)) (lf 140754468946108)) (node (node (lf 1140973581) (lf 125351037239324) (lf 1140973581) (lf 1140973581)) (node (lf 12684927125) (lf 138003608715290) (lf 12684927125) (lf 12684927125)) (node (lf 1567320846489043020) (lf 972880879511273532) (lf 1567320846489043020) (lf 1567320846489043020)) (lf 3162407)) (node (node (lf 50031738724379) (lf 837765194645454894) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244511) (lf 127558583386192) (lf 35738356244511) (lf 35738356244511)) (lf 614443) (lf 3391845)) (node (node (lf 1335331) (lf 1135032458745249856) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 693632413309550606) (lf 5973286983) (lf 5973286983)) (lf 974947) (lf 86870479077406))) (node (node (node (lf 1384601) (lf 927843783054671900) (lf 1384601) (lf 1384601)) (node (lf 8707655931444491223180) (lf 1022408384407977998) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104419557713788950) (lf 1153018272636338212) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 9408965512754617893054)) (node (node (lf 1812127763) (lf 783713203023888414) (lf 1812127763) (lf 1812127763)) (node (lf 135252682408102) (lf 1022435873809694758) (lf 135252682408102) (lf 135252682408102)) (node (lf 843875) (lf 140752388145222) (lf 843875) (lf 843875)) (lf 3326265)) (node (node (lf 33537051025429) (lf 1116988373153349678) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325167) (lf 5682263784414951669772) (lf 17114325167) (lf 17114325167)) (lf 9224444023323630321834) (lf 3375481)) (node (node (lf 1368103) (lf 1117004865827766348) (lf 1368103) (lf 1368103)) (node (lf 5302214723) (lf 7969849201842958352398) (lf 5302214723) (lf 5302214723)) (lf 8523817079) (lf 1035940073541779532)))) (node (node (node (node (lf 1335435) (lf 1135032459349426276) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 1144031961552781398) (lf 11342766245) (lf 11342766245)) (node (lf 1062962225558880396) (lf 7010591491709087449108) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 13872496543863466033208)) (node (node (lf 81000833945388945089052676) (lf 963882476215304220) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96218744414351) (lf 1022424877485293588) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 999902483180912688) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260685)) (node (node (lf 10671562903) (lf 1116979577060327454) (lf 10671562903) (lf 10671562903)) (node (lf 94905178124558541550600218) (lf 140754334187576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 131407277777063) (lf 3178833)) (node (node (lf 105014032031895) (lf 963872581281824826) (lf 105014032031895) (lf 105014032031895)) (node (lf 8338874188302428700867) (lf 7969786150348663422988) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8523735119) (lf 3539327))) (node (node (node (lf 188423) (lf 1134993975837704220) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 1135033558256894048) (lf 12550774955) (lf 12550774955)) (node (lf 1071978770998018190) (lf 7969786155846221561878) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1024123)) (node (node (lf 96216999387275) (lf 117653784674332) (lf 96216999387275) (lf 96216999387275)) (node (lf 11215908654132547092496) (lf 1022407285701640218) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 6107521051) (lf 1153024871048380472) (lf 6107521051) (lf 6107521051)) (lf 3277079)) (node (node (lf 5973155865) (lf 1144008871808335916) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860061) (lf 1022435875822960708) (lf 68723570860061) (lf 68723570860061)) (lf 15638241449) (lf 3359067)) (node (node (lf 6510092319) (lf 113256140750912) (lf 6510092319) (lf 6510092319)) (node (lf 98531217785703672605851654) (lf 6051207674188580175886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17248919729) (lf 9060483100))) (node (node (node (lf 79791760605869320014184452) (lf 95661806960668) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292645) (lf 1022425976460066828) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564352197) (lf 7010591495007622332442) (lf 14564352197) (lf 14564352197)) (lf 14093884496544902529086)) (node (node (lf 139277) (lf 139646433230876) (lf 139277) (lf 139277)) (node (lf 12617810068) (lf 1022413883442593828) (lf 12617810068) (lf 12617810068)) (node (lf 140202699514015) (lf 1153040264479834172) (lf 140202699514015) (lf 140202699514015)) (lf 3375405)) (node (node (lf 85232590831888008332066826) (lf 95663954591790) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 1044959922616074328) (lf 69823350956063) (lf 69823350956063)) (lf 2056429) (lf 3424615)) (node (node (lf 11476983971) (lf 1144040757645852736) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 6936723447322287325198) (lf 7047028805) (lf 7047028805)) (lf 679987) (lf 1026922978548154426))) (node (node (node (lf 1006739467) (lf 1026922976333217820) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 1022424877082640398) (lf 1433647) (lf 1433647)) (node (lf 119311441748119) (lf 792724799251415078) (lf 119311441748119) (lf 119311441748119)) (lf 17249050873)) (node (node (lf 10403111059) (lf 9371783745845017919518) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 1130506872374657072) (lf 1515577) (lf 1515577)) (node (lf 1859747) (lf 17181687888) (lf 1859747) (lf 1859747)) (lf 3473723)) (node (node (lf 237589) (lf 9298194936729743179822) (lf 237589) (lf 237589)) (node (lf 35738356260913) (lf 7010429357724455305228) (lf 35738356260913) (lf 35738356260913)) (lf 8389501005) (lf 3473785)) (node (node (lf 15503532199) (lf 9372062994310682837068) (lf 15503532199) (lf 15503532199)) (node (lf 13758980235) (lf 972855590743834638) (lf 13758980235) (lf 13758980235)) (lf 8523800663) (lf 113258758144078)))) (node (node (node (node (lf 1597603) (lf 1144050653250650119) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 125351037239386) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 6493947550754970746902) (lf 1695823) (lf 1695823)) (lf 136905775456473)) (node (node (lf 112711552868493) (lf 1035940071326973980) (lf 112711552868493) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 1044959918052671508) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 66526963769417) (lf 7969849220534656024624) (lf 66526963769417) (lf 66526963769417)) (lf 3260687)) (node (node (lf 14429708439) (lf 9298194927933650157598) (lf 14429708439) (lf 14429708439)) (node (lf 105015911211163) (lf 124807186874428) (lf 105015911211163) (lf 105015911211163)) (lf 9076870068535266394310) (lf 3293521)) (node (node (lf 122608365592731) (lf 1026922976333529146) (lf 122608365592731) (lf 122608365592731)) (node (lf 13758931139) (lf 999902480764993548) (lf 13758931139) (lf 13758931139)) (lf 2089199) (lf 94560953008133))) (node (node (node (lf 1237127) (lf 94562295316508) (lf 1237127) (lf 1237127)) (node (lf 11745452171) (lf 1144052852273938528) (lf 11745452171) (lf 11745452171)) (node (lf 101553310987325458780586000) (lf 855766397941694486) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2072827)) (node (node (lf 113811198697611) (lf 1135024762163740700) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879686313) (lf 1022420479841370138) (lf 11879686313) (lf 11879686313)) (node (lf 6510305309) (lf 1153025970560024632) (lf 6510305309) (lf 6510305309)) (lf 3211553)) (node (node (lf 12416393365) (lf 94564443177004) (lf 12416393365) (lf 12416393365)) (node (lf 68723570745373) (lf 140754334285892) (lf 68723570745373) (lf 68723570745373)) (lf 909421) (lf 3490139)) (node (node (lf 6510092313) (lf 136347495645248) (lf 6510092313) (lf 6510092313)) (node (lf 7896134315035445444742) (lf 675618014800035854) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 130857723297968) (lf 136348502523932))) (node (node (node (lf 1646727) (lf 95663551791132) (lf 1646727) (lf 1646727)) (node (lf 103915460059277) (lf 124809469067276) (lf 103915460059277) (lf 103915460059277)) (node (lf 14497235140) (lf 999902481704517658) (lf 14497235140) (lf 14497235140)) (lf 141304358953183)) (node (node (lf 5436219409) (lf 1117019159478976540) (lf 5436219409) (lf 5436219409)) (node (lf 12416508055) (lf 1022425978070679588) (lf 12416508055) (lf 12416508055)) (node (lf 139652943691934) (lf 122058542022718) (lf 139652943691934) (lf 139652943691934)) (lf 3244337)) (node (node (lf 86871821664394) (lf 918829987938271278) (lf 86871821664394) (lf 86871821664394)) (node (lf 69823216607263) (lf 17181687907) (lf 69823216607263) (lf 69823216607263)) (lf 2056431) (lf 3391851)) (node (node (lf 88255274378863047984037892) (lf 963882476483821644) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 6936768483318561112078) (lf 13490512069) (lf 13490512069)) (lf 2023635) (lf 136347495432199))) (node (node (node (lf 10403029131) (lf 1144016568389681180) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 124809469083662) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804250415303) (lf 1153024869840420902) (lf 135804250415303) (lf 135804250415303)) (lf 3416479)) (node (node (lf 1220629) (lf 1116979577060065310) (lf 1220629) (lf 1220629)) (node (lf 11511308769138242289688) (lf 1022425978875985968) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 107598678076773038304280612) (lf 3375425)) (node (node (lf 33537050976269) (lf 9372080992216517935150) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362592305) (lf 8559955859918876213260) (lf 4362592305) (lf 4362592305)) (lf 2072813) (lf 3391869)) (node (node (lf 8486285992611741450374) (lf 1026933971449806926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 6124994653782087483412) (lf 1679437) (lf 1679437)) (lf 16712130775) (lf 1117010364392734806))))))
set_option maxRecDepth 524288 in
private def p24473 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x183c20f8b5301ba12bc3188b5b026a13ac25283c51692038c6e744a596a62d6c1ec841f0bc6176c23484a50e5e1db438d84471a3e2d2424a80e3027601d268fc3ff0782145c00c8b3f080e347c53244af9a8a12bc03a80e3169211e45b04d45883e3512145c28b03fd374639586b18ef21ac2521cda30e791da62af8569007a010c2198a430c5637445a48dd28bb31e043b485d896932d4c5a484211509374e2f1803f0086176c24a87f516b611ac5a44dd1807e2ad26e7c30900e920260e288090d69372e6e581010e5b1cb4353c77b0d4d372e1ea84a69b731a4c3444db58d8207326a2c6411b95290e020803f0bb60bca514c0eb022519762af865d0b81287637486de939f00fc02082f48ed71dd43b585d893531db439749878d7a256e3bc869890331cbc404c76d0d81197632e85db0eb30c14318465d8fba14c429d8525061613b43eb86410ad2157c24c865d145a20845218b61095612cc50e84d900ea112c07182bd086625fc1d585950e4b17e42368d450a1d1a4e3bd86928cbb190c32e899b1012206232ec7dd0c5614c429d8525061613b43eb86350bb6190c6e689a5146e16442fa8725027a272c1a8865d0f261d9c3ac8db90a211c964d2880f13960d4403a82bd12e20b044a285f50b22126469f865d03de1e443ba82f30e4a043c2558d8d142920663ee87d70a7618ac2ed881916620d441ad895b027a0bc24adc075057a256a40cc7d70fba14ec5b088190a6219042b4855f051607fc00f84ab09b213741e181a70865206631586410bb6206459884ab09ba25260d282f29257047c17948198bb60d2c1774817807e010417947dd8bb61f6e182862e8617157c18587d98a6616ea185c7d70abe36d418582250a7616f23ebc55f0a7216ea185c30b14521f5c3ee89cf0c862c9c3ec82c10fb51f762af85c08fb7261c19a89328fb31f6c3ee80748faf28a43eb8b2707062c1a3ebc30b1452190c40b8b2706760cc449587d90fae36fa40bc30b1452190c4d48817103201d41608949065a2c9a6daca29164e2c5c1c08b271b6a190c4c34db5939e0cdc445430b9452176c185863102820b4a514cdb51452373450f84c5119d37362748b529b9713645b04dc98d921a226e3c5e308c11a3602b868d0e6137066e0868a9b8b0f6409a84eb094e111c6e1c72f1b831db438d4dbf858201d26dec643069136ee01e82a8903b206c40e80749b7307bc1794db7828601d20b1c4ab092505860b1801502c134662cc85f71a3128a651488db097e28c26dac5e10bb614cc31782c90a0d36ce1178335062d36c615c85a3054936ae18b8dab097136be17a82ef01ee04ec0904dad87260e3c22f4dab8df61c0c3a04da98c82180c2d2866a9b4f1dd439247158e961c526d2c7030df5368e3b387589b430ab4141478b877a147a378c78b0de2195e31c86570ba60c4a6cfcd1d0ef936762ab855306e233ea6cdc34f1a01351e2778d469b3317d42c886549b2f038c0624d958766143a6c9c3f3082536461f380749b1f1a3402b46e98eda1ba2399c7330ddb1d243764d8d889611ba6c5c51d0a7936262c085ba8ec31d842a846698b3e19a23bfc6370bee196233fc67f0efd361e11e856e9b0b0e9c2094d83846e350a6c0c44d09251cde3c687368cb718e432d4d7f877a11ea6bec5970cb534263218d089af7090c0ad8d7986c60ca26a1c6431a8535de3218363064535d62278451004135ce321836b0cdd35c6321836519f535be306811f05e935b630682f49ad70fec1fc80209ad318e42fa85910cad145627785149aa70fcc6a94d678ce619aa6b2c36f0cd5358e27984f703fd1d7668286548d0b1a143ae85508e7f15443be878d0eb91a06340873e9ac31e0439c4d5f87ee0fd40104d5d803a057a6adc08d072a03ec01047578eae1e426acc4f509ee0082194c6430651355e2fb86549aab113424a4d538b1a34ba6a8c6390cad353e060823d06ce0a926a6c60d023e0bc26a5cd410f1534fe31c822d1a7d1d5e3ba87569a9308c4140475f8ebe15426a3c3b30a2935163ac87670e4d34fe1aa82ad0cba34fc1404d4386c60c8268cc63b04620d6c0a78d190cb9195631c86549a831e343be46db8ece1b6a69fc6db0ece1e4a69ec37b05f51a363b2868c9a77179c07c82f08a2f0e3c1e0428f8082145c14781fe814300ac13280a09a731a9c3bd86be9a6f03d42f34d358c1a048267ec5a3014e02842c08083047e15ba23dc60b19f911ce239847b0bcd34ce016813f00e909160e981ec83af075c1224d3187be104a697c643046e15ba245c14307d2122a696c5a707e615ba245c041043601d2242c48b090a179a695c04307c601d2694c0fb02bd349e27986410c06179a692c2691a41348e18d815c9a4300ac05046c98ef61b22386c7790e19347e07280a29a3b1e343784d1b8c720d6c2cc82310cb6346668783169a2f13c428247018c1a179a341c6830e010e861d080209a2b079c03a4d1383d6344627883a70a11342e32183208de718e468586850efa341c379867f0f1e196432d85c70a7e191a683c3150b9a341a687c78f1a1b1e043794d0b8c721bc43c583150ba61962684c23d0641341e18b85430c8d34162a8878f0ebf1e043af4d038bd215dc3234d018c76054418b46ff855a16641aa83870cae1bfc67fc78d0f1533f627985a903fa148a67dc6070cdd) (q (ReplayFast.packedGroup 6 0xfcc26d4321847a0c82723c54f0971391622684609c870e7c22f4e41868209c271fc31b02c138f60f585870a1138ee1a186509c730cb471bc22f062d38d62d7856e9c6712942204e3186ae1962717c2371a1538b61208e2b848635d2714c0811a41389e0f1826c9c4b15e419d86469c471d4c27e4e218756147a70fc4990c2538766a586469c370e3c1df4e198c8e367c18a4e119c22147a70bc5a50c060f841f4851e9c2b03dc69a46fd87361bf402b4e138c261d263a4876e9c231cd429286129c1f08f41544e0d810a030a705c67f0ee138260a184b49c0f17ac29386149c0b1a2436a81f09c07369c39d4e0186ba1bec6fd4dff810a032a6fec6890dc60ad26fac1eb05a137a6348839a9bab0454358867c9b0b16146c24dc5810a03126d9c585074e345a6d7c5890c9536ae23c84b49b2b062c5e34d678936184a6b2cda708d934fe07180c8886315842184d3d871e0f0a683c5270c2512be01d84ae8e5f18dc3974cfd8c7a36aa514c03d1be91c9627787248f1b273c6d74781805633f23bdc6371a0d1bfe31c86fe8ef303746e247758bf23652190c64106411dce2cc8d3e8edb084469e476789de37a23b2c5df1ba91d8e3208d648ec305d4341475b806e28a232ec4ef0cb90a2e020828a8eab18f46d947518c82359a3a7c07f1a51144e2778512862f18f418b44fd89da13f2287c4ef0a1d077e01381de83c3009c0f041dd804e07721cec02907390e6e014839a812b008c04a40978046025a08ac0370229044e01b8112822300dc0884103804a040a056c035015902c601a80b0815f00d405740b3806a02ca0f9c03903e507c601c81f0820f00940834105804a0412080c02502010ede01d83b6876b00ec1da46598c721962288c4ef0a211d2e3c0874e8e931e343aa47238f1a1c8a005c76500151c263b287088d971d9436546978eca1a5a370c7650dc11a7e3b2869e8e3b1d9438e47118eca1c42383c76d0e0d1b4e3b686d28d6b1db435a46a98eda1aa2394c74b0e511d0e3b387608e6b1dd43b9470b8eea1d4237ec6fd0e151c8637e87348e0b1bf439047038e921d6a371c7490dc51b563a486d48d9b1d24366467b8ef619ea367c77b0e851a463bd87048d1f1de436745518ec6154202bc69100ad1a2634780568d0f1a2402b467d8d0e015a005c67d001519ee33d800a8df71bec38187971aa137ee1ae8151062a175c31c83170a9e174c2a48d510e731e3c3c08739097135f631c8d7c862718f418943158c7a0c52681c6371a0512e631d84b889ff13b427f4dcd8c8237323eec6410fb9365e01e8d968faf13cc3eb4df98b023762185c63f061536c61198db08cd319043344d35807e34d2147c219051d028607280a08a2f010c28b4d4f8b5e353a6fbc5971aad091610b824483ff01040ff43c380860f0a1e3c043078d0f0602183c0877f010c1df43c580860f12336c6410cd919ae320866a8cdf19043374cfb8c8233ea0f6c02f03d9193e31f864e814b00ac05240a38056028a0ecc4f703b10e5e27a8396818f00f406340cb807a032a291c4f30a45048601f8120819300f406440c3807a030a062c03d0189029e01580a68a0f13c4283452189e6148228fc4f30a3d0ea601883a88647190c19143258c860c92193c643064d142627885088ca318fc328464d8c7e1932325c63f0c9514162be85049a3f160c68f4d638082358a257c3cd095d37d606180871be702242b74df1878613d41c985e688a7159c12182410bce114c22a80209bdf334c2758cd69bdb159c6f64dcb826200a46e54ded8aca023c6ac494992920bba6f5ccb7070a326a6f4c5910a21379e11e8361054936e627981fd1b7135be1b18d6e8f1717fc2d084f30a621e2a6f2c385198128662fa85f71431378e2ff84ab0c61378622684629bbf04f409d86309bbb16841f984349bb705dc0bd8b7c860f180429d83070c5d24066ed8901139606d44484ddb9bb606cc0db88d49bb724640de88369bb316842e043098c020c2408b82f09baf33fc3a646f18c6e1bc26eac4770c61374e2f685710c8f18dc3234dcf89e636e26e6c5fb0fb91b663b386d89b9300b401884649b830ecc5a24db98a6217f43eb4d418a6216742de46f18c8e350437847138ece1c4a341c16702e62e1a1c3c7890d060e1a23ac4750bcd35161a482d69a3f00ac01782b9046609ba140c2ad05012d6e2b185c096a71b6c37b4b3f805a00bc532c30505a91fce1018af08fd336e402b47e78b4608f41b082a880cb018403282c28fbb167c33547d78b3a1482140c22d0501141627885330a090c2e18587dd005600c42b484170fae1fca3eec30b005600c42b48417005600c43eb87e7097a1fa23a9c7670ea51f5e5a98b3f080e299234cc0350ef21a64057476986da0b0a345c6410c860a441ba465d8b22143a31ac76d0d16015a2f1c721038a1bf436244af888a12966e08056861712943eb87dd0a76157c2e0830b0cba1da42928635095e18ac2f1807502821cba5a4c0571b920772397c5ed0ae213b416a82d303b60cac27f86470ea21dd43c145e3962e04cc5a980dd0582039407182bd14ca2a1403b80350bc602bc34c87790d7a373432181cb038a0cf41a48b268bc719043218181031a0dd459844af96a603743078b5b07b204d427584450e361db439784a6894b176c3eb87dd0a76157c2e087690a62) (ReplayFast.packedGroup 6 0x3aee22684b48e971d2c3b84e239c461dda13ac27504e2078c11c80209d73180418282f09d6f12f442f4e538b0e394a75ac53b167e01d2759c0f91d63187c2f34e9785fa3a5c0814eaf84fe07c2755c0f90bcd312e03e80e11a42028c36980c307e616bc6254ea38b520a82750c0eb020510762a98561082d105620e85590829178e06e85e3087d3a7e12083269d2f1bb43564e8d81ba1b0438d81c5087e060420f86d29d171ac4347811103e2060413b80c29d07146423f83c29cbb156c2b684189c6705cc0804d9181da059c0804d818c560fa429e85090c5610de2be853c886310c421b4cf98b4a19ba158c6890dc60ac263bc4eb19f131b603784b498a701a425a4c4d8aa6158420c4c4b8b1a397234cc07b0d31311e1e88634985f182c2d481fd0a4130362c586508d9b010409c81f500e907860e8804b009a1b5437686cd03e60bf429381e0981712d42fe85e69807115c2f34c0181d604025edc10117b3001404a4bd585c6179a5e7c07f01452f06045815e977f1a9434781f28d3701dc05780970d261a6a5d8c1011d06044a058c07701611d1e755869c8da701f407080c48caf33fc68e86568d9f1774179468b8c7a173c3a186f70f26195a2e7c5cf0baa19866a884d19a1e0c4a1dcc22103d90c6630082ee85bb1304262889a853300c46c842878b42160416e85bf0c4e0c642d083f3050e10d42c083b90ade0b742df862705321062221c5f3093611b214cc08705320384061858106e219e4328825f1a4111062f585ef0c2a1ddc3b7875319fe13f429f8d50877b174c18942dd8b420fcc1438435077216042dc84410ade360420b85a107e610d4071842f0b020b741de8e9f1a79110618283198c7e3a8a143c3b90b02168418c85bf050e069c34542878b420fcc21983050b42160418c85bf07720a1c1dec2dd05b21f5a143c2250cca0fcc33c863f0ade0a1c750806d07be0b0c12c841686330fcc2d0862704520c6421983e31d2e0fcc2d083190866010c31382db0b7219941dc86610b023a341ff841f077a14747458181033e19e431f86450ade10643288081059611842208d75039e07542688c0b02ee110a268c4d103e61b4c36a869d0d721b3c5fb8bbf179e04d407781108d9f03445ff80b304f6314a268c205040631b2221cc771902312c5ec84e709a2034c5ff869f0e8d110612f808108c235d40e781d508860144029804b08821c6c38b87190da6256c36781f317622ffc09a8bda976331345e08c028887300406f8bb1181a110c102820b17aa311c5ffc07b015d110e06f844307b2110438d87190d6a1b4c367811103e62ffc5e0c4e702ee1342221c0df181a2f0408886b70e3a110a5e0cbc1185e09ec0594c0d8d3a1a8c35a86d30e0a0444220805507b207cc6174bb181be00145d880af0d3a1a8c3698705088201541ec81f3181a03ac6174bb18002000c06f8bd51c660f645d880eb17812f56102820b17a9300669080cd08861c6c38b8c0112b600140578bb901de2f22221c4e90885300635486b5020604446004eab8d6a0442745c66509b910f622885e6809f10f402784429a63182c29143198c4e19941dc858107e6168418c43b987e6168427984f10bca17741dc8627045214f41f18433085e069c75543b98b4216042df83b91a6206841f98e8d007a02f42f2819b1ab2042c07e4d318b4216042df83b909e617741f984331a623a2a1dcc3f307721062756c3d9169d0ee67568eaf07e63a34112804301ca10d433283b9060601d21dcc3b909b93abe2ee84f307e610ac07182911d3e030c69e807d082d3ab6112856707e610cc21780e305223a3c33283751c1a3aa61a083268cc30fcc2d08661086610bc0d38ea90bca17747554aef96862bbc2868b569d57199416d849509b93aa61f985a10cc210cc21781a70cca160434585bf0c4e0c6618c863f0cf10c660d38665007a3a342b7829906ea0b7418c831f1caa1372345c0e305221a2c5144ea38c8219e274ec1bd11b93a5e751853c9d2b0b742f34d81844a3a5a330c0430a1616042d083051d3a16fc11483e30a7a3a8c74a86410cc237c416d8d809d4f17c42f486150eee1dc46d1867f0a1e14fc3234e958b42160474e85bf0a160c141f182290a7a13c416e86790c7e396c74a4ea58bea35a43ab865c9d4713c4750c6650cf218fc16e84851d293a762c083f31d3a039420c4d3d87be34f274fc22500860fcc74683b900ea04ec6c04e9d844a010c2c083f31d1a0c0c69880749d3707440ee4e9984c607b274bc2591d1d3a5631f8e93808637c2748c9c3144e06f44664e8f8522038c1614e8d806200ac20b4e8b89ea17941e184d3086a06842494e898c860c9c2b385e69d0f190c3804e8582023a0e35386b29d0301fc0af4e7f810a057a73ec5991aa139ee1078d8e9cd30d947348e6a9cf30d8411e83289cef17bc32c432186d20c8273ac58b068a1932739c5f70cb139c60fe82f49cdf03dc0904e6d860a0b4a3bdc151069e1dea735c60706ca19aa734c56306511dee198877a9ccf0d0c32647598c021d621afc35f0cb139962cc865a8ec7181c2d687629cc70c141684e61846609c272fc23305493976119856e9cb711342f34e599ad615ba72bcd4b0cb1395622983269ca707ac2834e51893611ba727c7350c2d3936055859b050531060c181871881392e31a869c9c93))) (q (ReplayFast.packedGroup 6 0x30cc02a8051009a0804074801d15ea2bdc7da80f301ea34dc627851b1f6609dc300860d05ce14f41e18c8d09f2140c6488191191e0e2c08886b30d6e1a4434f839d1eaa0ffc5ef8f971722101c6494fb585c20b4a7d9c01b1d8a07fa384c5030a791abe235805500a23a8435286ab0d5e1c3438487211f6a1282789cf13094110f60b98f9917210b867d98c6b040631d4170843c9f6b01541c583b5073610ec6494fb39f4e30cc02880e9003a10f430582e10c02183463a820919323ebc64a8fb1192211ac08a86b30d4e0b340818c109f630f8c1e14faf82863eb61f484b4887b2bd457b843c9f5718a464d4fa998ea0b7c6414fa795ea2bdc75580f105c60b4a7d2c189030a30cc07b8c4e9013049c0c1880902253cce0928e851e653e8e03b80cf015d3e8675581209f3f0ba42f34dcd8cea37327cec3e1077d3e6e0ce8c4a9f332bd457b81810312312c5ef4f5d81d63d727cbc07d01c2028a7cac0f1034204827c9c6d306ce3c8a623c03b188d3e46007801300e90036006801100e939be0cc8e6e97b71a4c5ed4f8f8816025a7c6c06900da3aea7c5c037024a3d127c4c39107513e1e2ff85fd07853e1601d838b0df93e0e114853c9f03169c2904f7f841a009c09980dd095d36460968d909efb03ec0b24f7b8102020c2b74e6f88fa39ba399c4a70e660bfa7bcc50307513dde21080ae9eeb063c5ff4f45804a3d127b9c02502620f647a24f7183363832786c5831e1939be09e8e6e9edf0384690470f87960e2c1da839b0d221c3a149c5e90c8d0a2614482930add3db60cc8e6e84ab03b4080424f849e150c12a4819838a20642504f6b827a11f40904f6980720f4428686890daa07ca7b3c12701de060c40481109ecb121c07c81209ec708341be82fa9ec310ac1df4f5f885637125fcc0db17f13d760bb86bf8d7e07127adc3df0856386a7acc017018d3d5e01483d51b1d3d5603d80ac8ec31d845b7816b16e93d067a0817902d62922136c26d04e603940514f5388d62aca584cf5315ea0e145844f5387020e0c5794f51813a35627a7c0851ab13d3643a88d111ae22e444488ab06a20ecc7524f4b81a229ea7a4c1251e6703ac0884f2f9e5e2cec1e98b4e8fe73ccc3f98ae29e8f00240ee4f459b1e1aac0804f4381c201f40614f41957e05a45294f3f8ace09c43e982d29e7b363c30886eb05fd3cee13182d09e73035c79bc07901293cd60cc81609e67083c1048ad49e6300a40138adc9e5f0f6c1eb8b34969307445a44f2d9e5a05d40b58a889e5b2a4c0b38abe9e57162c1a386509e53035c06e8a5897b71a9c5ed489d913e149c44e4f219e42294c0b98a929e4305d47904f27802201640514f258bca118a791c07d018d3c860bc8a449e3f3c7c582820515e13c7e109820915c937c61f08df09e3b059c5624f1b82da2b326e8c1131ba2128278cc95b01593c5e27884f31e2b234429388ce9e23179422f40bb817610d2787c4e909ce2d2a5fac5dd17e93c3616085c09e170fa45ac47038e061a226f8c4f309ea11e41e14b5996b213ac5a848178bba205a3e9c02d0fa537062ee84f309ee0bc4179836d03fd0c563c78d0d062936a60bb817b1489362e58a838516092ff656c84fb16191f7e0b687de97f318d47874bf5823a0bca317c2d90c5d2f9e2ee855d0aca1794279803f007a010c406849708721fe46e087f695632d145aa846b15612f7615c85bc950b06cc47a481f82962662403cdaf11351f7e568817702f62a7c53087d381e601fc6ac46ef94c605cc550468d829e288a247c6730cd10bf62d584d719f501261f18d8a808b00dc0228bc6808f1a34250404580762fd45428a83091200e45ee803b17ea2a145418049008a04ec09e8f0d17ce2fe428e861117f901160248047008a00e45ee803b17ea00fc54282eb05be37c45f3851d17fa184425a8bf88093011c022803917ba00ec5fa803f150a0b941758bf11be207f46d487d3103e0d543ef4047808a00e45ee803b17ea2a1454184891e21011601c8bdd00762fd41f08f0b00722f74247803b17ea0f8c5fe83e117f2011402480470c220bf43de86ef0e42201c25f84a69b1708746c54f138e121cc2788c03f05d60b7c317851d1be1123e16f8be68913122424785e68d7f1afc35381009e1f1b040e54f0d80e20f0c1c982eb0bcd3c2e17582df0c6134d669a85e69e1303946904f0784fe31d2221c44b08853c161208d0a9e07039420b4f01889612e277fc59f1ae118b6255862c9dfb13cc74345c58b3a171277dc57f1c751aee34f86ba9df315fc7334ef78702185a77ac60105e13bce70e86549de3218442f84bb097a21644338eef8b0238ea75bc6731d6e2182776c861097a219c775c57f0c95171629885ba8b8717142a985c28eeb13bc3ba4ee98b3e39aa6b9c5ab09ae35ca773ce0b0c2536d631a8db49dcb180476f4ee38b121942192c07f06493a1e2268e869a5b13cc6964ee1873213f276fc6430bcd3b7610f82c28e931834178450f8c261d242874edb86a208bc3304eb79d6e219a76cc58703d63b5e29985069dab0ecc3924823836e208a769c6730c953b4632086070bcd3b3e25d885e9d9b08bc41d4ecb8cee36ba764c3a70a093b1e2928db29d8b182c2f34ec38c0e0bba715ce9f1c560c9a689c58d1a253b061d385850a120b3c2324ebf859e119a75ec4c512d1) (q (ReplayFast.packedGroup 6 0x8a46c045458a8a173a366c02d0d99041e09781069d6704bc12a4c8f81aa323a719c12d1c651a6e067869a85bb12f416e4e078be2381a384c2230e111a5e1a186969d6303847c94ea182723e5274dc3e71ef13a661018e9a9d2f06747af4e8582d23ce218cc30506311dd62c987749d070fa474140b1819e02c2730c21f1d311d9e2fa87668eb704943ad465d8bea1972145c21905151d462cf87508dbb034c15a8f190db9215677888549c3701f47b74045806a01126e2c0e11e450bf61b882fc99f3180c67c4db787be386a185c5570615145e1ef8516848b00bc1224c998b5e03041544c9589de34146b44c9385723982334c5fb0cd132461a3864c8df70d440a786fb062d320e2258cfc98eb181c3354c6b844a36da384c3e70e11116e22d85e698a7065462985af1c19314e0ca8dc4989f345c0f6429d847e0a746f94c338b4216fc2ac8434982316bc2194c0b8b0616fa600c0e509452f660718e0c977f04041238bd895ef06147aa408d811a022c2b7409b81360082514c01f03d91d1e2d083f30b0215ba396cf13073519a633a866885130a240718a288d5f3dd40778746854f01b4629429f854e158c14f46979a16146e2ad865083ef07dc20944a380fe3482241c581044e0a64209439d8bd23bca0fbc58d1a421052098c59d0a3d04761d985270e4903d60758f3280f304946004055891a0482007c13100f203d461980f118220154074800f192200ec1ce872c801f047400e8483001e01cc23483c303ee003c039801d023a11a41e1860b1d09120e00e80f51866003c039811d08d20f0c285807901e2304402a80e9043a088c63a8c6b03a22efc081411d80f203d461980f118220094007805501d204c408e8c99043a31d401c86af020504761ce811d192a04c403c80f5186603c46088025001e0154074810109461aac3088c83043631d401c851a873b03d461980f11f72304208ec11d192203d4619800f00de01cc00e8af515ee1a5a098c01d01ea30cc07c8c0b1925047607a8c3301f2003c037807315ea2bdc08e83cf07a2325464c8eb1096a120c755411d81ea30cc0788c1101ee313c0b380f5186603c4608802500aa00ec03c80f7189e1abc12a407981ea30cc0788c11001e01bc0398af515ee04c40978c9500f2320a07ac00f00de01cc57a8af701ea11a41ce8125025204ac6088c83192a047425a439d81ea003c039846900de0e7464a84b51d2e187464d4e979d42320c07a8469001e01cc037839d192a12d4307805501d22bd457b8d371d2e3042750c0f508d2003c039806f073a32547d584b49d0b0efc7c083c2873b03d42348037001e01cc02a80e9003a11ac6488c97073a3d845ef8c9307b23a1462780f3182200946c786b71f65392e03b8e4a9d0b03d464b846b19220074007807308d20efc7b08bdf083e0e74074818f0e8e2ffa688c5851a21392e067809681eb00dc02a80e9003a049c07a8c4f01f603cc6088025192603746058dd481eb324c074816d01ba13a4404400f992603d400780f3189e05b427487b081eb007400780f5181603740788c33024e03cc6278183006e3efa6e5c3e100e9323e03d8f7698170f241ed83cd1932324457a8af707b23eec64a443d9f0e179a08ec6231a6d003e1ce8c0b01ee313c0078c99087a32541ee811d182201540748167192613ac7258c8f1b963d1430880391f51392e07b8c4f02ce0f7402a80e91e8a00ec01a8c9117be325c2468f5a8e5b0e747a244a382021cb42514c0b9866324c06e843d192a304401b800f19320f7408e802500aa363c3558ea0887b003c64c8c9307b6037421e8c9107c20474608802500aa007474283bf083e3acc61980f7189e302c5ef80351f4a392c5ff4eb381ba3244012805501d2007401b867d0d623ed464b4e8588f2325a605c42b192d2e466c786c303891a5e07c8c0a887b324c01d8055001e32641e8811d18220374074843d18663ee47a2443d807601540078c9907a20474608802501ba19f4358805501d2044421e8f8a823b04b460840799d56188c24184b4801f30440968079023a3f04608802500aa03a4009800f17221a5c64a83e91d6601d425a80cd01c211a45ef8c931f4a3a143ad8c3301ee12046278c9100f60f347258f769d6704f461980e902021a943588f989723183c7e08c1100aa03a408086ad0dda1a5c64a862b0c4a37ac17f8c828d2f126400a8013001e006c6ba846080f3304457a8af700f20494098812f186632546418eb31f5e3aaa03ccb9101ae30447e08b9100f210246494079823a03a402a8f45079204043558697003a2bd457b809700f2313c07d85e71f8632547418c91079a324a7e1c0e900aa3dcc649411d806e04746194fc182ee30427dfc05501d2363c7dec6b702213eee74185e69f7303dc0b38c4e9f5f120c7d7411d803a00ec01c8c9118ea04741f1851d0785302e2408c0b07853ede07d85e69f6b3d845ef8fb39f4a04427d3c46902293e667cc81108d5f1aac28dcd8f073b037464942e18d661a9c0c8c1251d4101567d38c3305c2320c10a8c9900aa0f8c1f483e71922325464781910d5e30420c8cfa718660b846418215193201541f18c9107d232542358c93040e31d4028804d01d22bd457b80f31a6e313c1738115191a1ac40c886bd06fa13ac0e5405585c2320c10a8c99041a31ac1038c751f4e) (ReplayFast.packedGroup 6 0x104a85acc2f10f11976293865ca1670cac6e9473386620d44399450f8a4e143a6a4c1ef1a9142c62cb875e9caf17bc19883511cae374a710c59d1c4142be1ba82ee92cf30bc4b350ad86aa39922a4c5f711790ef632d86590a920ef2855c2310cd5375e6eb84fca15308dc1a08d42a14f14f42e14fa59f4a11c270cc3511c31367e1988fe51b3e0a4a6a4c2ab1a9142962c182b90b81428e2c08d868e07363c37582fa8cab165c32a452d8e0614b2850c42f213f0f841e142a183f208ec15047d98afa1f6284ecbfb0312311284dc673204142663008632a12f0dc482049a18cea40824c4c5ef0ca921e64c488791341058e22681628037005c00d8164a12b0304269836d023e06c243cc1bd10f1424e2df85c30afe19e2848c35710fd2d261018b48a11f01dc056508d84ca3002845c3e5006200f40718c6a9c47381c2938e22a1130d146064cbf86fe32fa843c581210b19e42de5083814a3e041218326a10316cc7bd4d2d847a34b27f0c5a11b1138d611e8e349d7f34441d38ebe9d0b15fc7718d11074e3b040f284511fc11fa63f48e84a0ff0fb43a145d186ba1742811c63b2045361e3218d86a0fb18fc2f34fcd86723f327d7c2411f5d3f4e1988fd2a03f15f480f50098ace402283dc6730c9d41e62978db28e971d2c7035077818e06ba766c2311d99147e301851e976303ac5d8507584620c4a839c32f066223a2838c38f07512f762c185a317b941be2d08432a03f167480f4ee18b7e104c2928ee09c3f36cc1d385251c3e117a72cc5a11cb141b668988ce9ba304ac6e84c9188be11841d28c90a0d70f942324c91821a01d22c5c58b192117466fd8d0f0ba141a611985a305720a82833cda50f2e1be4340844b1aa2151e2a384b8a0cb165c6a849638b32165c4b15063846e0b0a830c14f1219417e2c185bc9cff067473f41c9807e00f40d441c7838e012c0e44fa59f4a1c9a733c3431a16156c733505d811a059282dc24505e53ffe3058ffe8cc30d6c2cc82310cc14166046815c9fe315b4152466d81520aa2335c3f11fe116ae303866b0cda16ac26d50578c0e1f7282ac0c10361414e30581309acb35943c850518afa345a827c58304dd41362bc839ca097160c138468589de1a12824c4f1048a0b42823d03510ea0cc446a50458c0a179a769c57f1da532ee6438cbaa08734342ea875e8cdf167c33750418b3e33ea7b1c1391ec540fe1aa8e7ca07b164464a5039814a3e041218d78a06740cc81c503b8afe194281cc945067a212281bc0c1053d40d619e832f134940ce19d833911a940c62d085bea05f35a4508502d8c161f5a802d0052039153619e88748a8b15342a2502b86aa253a6c3c5a31b0d40a62bc833b0e653d562d18f54962f2c5c1c28b06a04f0d441a68972a04b0864161502389de0fc43424c7586e231d2810c60706e21f7280fc52f0b7d40762c08fd0a0370dc467d501986e2135467d4ca989d232a280bc1a90cca06aa7edc08d1fb54056087846ea0270cbc19688488a3f169428f43738c0a16b41b950118eee184a1b9c4d506e619ba7ecc5791c4a0ab41168fd90f09403e1f88742a01b14bc617500b8c1a24aa4fac52713e940262ee83631af2056c4e781591ab1401e3068452a00b386c2194fcd845a0ab47e650039ef60292800cd1d0ba93ffe2d3851e8bab15342ea83129ffb14947fc4ffb82a205244664ff98c020c143194ff791da06cc4294ff587b618d27f9c5fd0a3d3fc62cd874284a3076c12845238082010c2914fef8ada09ba7f6c1d303fd3fae1b28e2e930f261c0e2476b89de1daa7f4c36d1ce13f9e1b68d4c9fcb0d3411883169fc71a6c12944fd8aea13f27f0cd5f08251a162c986848a9f153c18b4fdf80fe05927eec2d905493f6e7db81649fb31b641294911829e24423b5c5f90ed514862d286030a413a3631a8e8c9ebb08d47ae4fd78b5a0dbc67d4fd5829205444654fd3865e0cb44284fd187e610627e7c3411f753f36049857b04a53f2e037806905853f2611282c287230e441fe4c3b987606245f54ea9846e3aa2717c3411c5d3f1e1f884b88823103c208856e9f8b23740d9891c9f873dec0514fc184da01fc1394fbf81ca029a28dc5530ac2104a283c51b064d0e862c28d170742141a7ddc3611a11357600c8d5c9f730d9c6844fb580ae1c1421f4b7782ee05ec5bb4ea383fa3a8a738c60b1ce1321e1be837f190d3ece01f803d0361365e1508d9705513ebe70e83289f5707e414f4fa9882a10640188d5e874307941d04fa59b4614527ccc3570efd3e5611e836706513e4e1f985811bba386c20c4f8586ae196a7c0c07f01493de62c185c09c4f08d47134f7783c63d827b7c13b02413da60fe860b185e0bbc29282f70c293d8e07881209ec308ec0fc81d89c33374c3be8d1d19fe17b42b88e19062e174c2a48d5089ff15c42f684fe9ebf15d4156816904a53d760f181d89eb7387474f4f558466160c2b745d182a2196c32c85490a8e174467e4f3f88f630bc79cc3e3077d387600b801b02bd0c9600b823504d90206052808106491cce70e8d508df70cbc37d4137826e1cca75ac5391d6939563218e54992b18e464a472d87aa1cb235fc12d0d7d3cce0938f5c9e470f2c7c24f1984123da2789c5551e7d114e32184528d5f063c357480981de20226c0c1271ec50e762f7839c8b9f)))) (q (q (ReplayFast.packedGroup 6 0xb4a04cc5dd1d3a18c431985b909e213dc86e853b0a7200bc40b84f31c9a02d417886cf03fe0a6c05b82d30216026205bc26901cd02d62ee8e9d0c6600bc40b8e4d0c6216e427884f721ba14ec29c8ea1059e0d041348fc51ab2039c05a80b71ac642ba7e2c52d1e1a13c408d872f92021cbc7e24f0d89e2274439789da9d4300bc16980f101313a7640b855d0aaa3a742df90d7027a12c45fe4e9d805e205c2ee855d09e2155427b85390a7643743128f0d0b8201d46ef90d693ef1794232452d9d3a27dc2ee852521d218cc30788170aba15542df90d7027a3a8478c8bfd0a5a117416a50ef89d22d026dfc33b1fb12ff627884f7005e087c6df81ec8a5b15742aa85250b7e205c27984f70a5a08640ff82bd219a01d2296cbfd0a4a3cbc2964f1989e613d424083c29d43177429290e913ee12c43194ad589e613dc14590d7102e177427890011cc20b4c0788f631d42268c6f6452d842a3cc40998ad500723c645708adf01ba14342964f1989f6074459a8b3301ba3c6256acad509f62ba274ec4f113a213c474e50eb9f8a274268ac8170bba0ae415f82651ac6419c17749f78cf243aa4fac9f513ed02666ac855509ea09d404c8d14a1db15542ae9084a1d714942aa855d0b7543a629285550aba16ec1828678a1cb13c419e88dc903713c440d90e4a1cf275c29389d8870f0e1c6e950e5a0123f1286fc8931fe6235a86bc5dd09e613dc178828b0d9d419e2ee85670aaa09bc86a82b9057e0bcc1ba9067023606846f650d58ace155413782b9057e358a868c027041a36d2867c0e100e942f610e8d62a0fb13cc27a90bc9d3b3a7451941f58bba0bbc18d8085134607d41ba50678bba13cc27b81ff05de268c1ba50238bba0a4414682eea00313c427b82611e9f087c0f64e1387ca11823f4ca55158a035c09687e8961700147194afb81ee3d3a288c5f10bd6149c709851095072c2c1c28afa83eb15742b381f505451c3e27984f703fe17742ae856509e221a429e806d07c63dc421988b50e1e02ac4d188388e1f29c42dc8a828a27190c47388530f921f2c7dd836106560d0c17882ef11d207f40fc857905261e143a98da30a26179c6ad88cd1b0e160426088a48a27239c47185f10bd207bc42987c909e2402412288dd1f8e0b5427e85110a2623347b1859308d213043874de786c238bc73c87c90f9618041828eb9063203dc80084f10aba40246ac8245010a0b546f38f630956378c2dc8632a0030d8418c81f91cf23ae407b83051f760d0c4748e2f0f921f2c7728d5b119a13044529001048a0b54086844d1aea056c09050018b0a361a7f9c1b7037a20e27e3c8e711ba149c4714d6f8ab6158c2de4b8d82da05ec5c647c382ee05ec5c047ad8af20a4a1b9c37320123a1a377c01f03f60f021b9c7c30f5a00b4015864306e618343778e5a86e71f0c1b18d6f06e6047c75c86788f8735bc3d9c3431f751eb63d987c3097a1eb26b7c3631ade353410d8d631d0d33d627484e719e9393629c853b00e933be67b8cef08422fea71bc5a1008600f41f984329a0f17c46834dcb8b2e26222d2c5a50c06148a6d0c5a10ab216ea6a8c5311fe5351e1168da096a70cec2bc83551cfa0ab411687930db2125e0bd8252881b00fc0218496880710342018742947b028c05385831ef528ee0218dca946b0fcc1c78432945f0ccc71b466d83de19b2511c335045e0d6c509c59909a1280e2fb906693df1644117857b1929272619b86f293470bbc0cb82f2928707bc6d18550922f112c7e347679ad21d5c3b348d38ce61d8a304c607091d15462fc8d468873288c21c90cf207628ea21cc551142610e451a860909e6433c51d844d20f910e686b89a311a6272448b8a3d219e28ec2c885f5068e250c11786fa817b0fec05e84388aa3245c51e85510d02435c4d189c911a6153e1a885f708960cbc0a784b920ce153a4b7c2311c9a2d4c6804917a19e3b4c51d4311889618f43b5831120451e1e31e86470f0a1df480090aa8e7f13b42b8873f1ba51bc627984f10a791a361a884d18de21a342e684d08d1b35442e386f08aa327242a890d111a6435c4d189c9066215443c38dd3145e133468989ee8aa3250c2a889430df2435c4d1832d0f2a1a344b7834d20ea3f942e9903f147a408448b814911a51a3637c90d713461d8c51e83511c721a3446945518df2435c4d1832d0f2a1e1c117863d21ca25bc86a8a3d0ce628ec71285791ba617242e68a2f0626403486f8a351406288c2c983f10aa1435686b89a306a24352872d0d713460cb43ca86f90f0e0d3483a85cd0ba6389481f8a3b0ce628f23a0c6810f2a1d046d290e386a20ef2870c4f1047e35d476850dfa1ae268c1a782fd122d437611181eca1b73dec0504b9b82d22e6a86bd0d714450fd61fa90a2a1b330f40c48beca1af234c26284c314763bbc4f750d59afa196c32c8d99140616642fb8a3512de35fc509454799fe1cdc22585471aad351e2c98d46a1a701fc01050d19e5628ea867c4c511a541ce839887f067a26b2866c02f005a0b52865c3ab088543260f783ab1a6104762c9811c8cdf13541b5866e9b13167c6c450c78a4e1dd2862c44b02a212e2861c5d70971143e2f983b30b26143a860c091203942fe3be8dd29acf17cc6b350bd87c60f02649c583192542ee33c85c0a1730cdc44950b78ada) (q (ReplayFast.packedGroup 6 0x26427984f113a2439c3f187e50fbe224a04cc4f109e6089c29e85b907d22d644e6406580ca0c1427884f300ca026411485e50a7a105c1f4845e813302644ed80b50132019417b852d09e213cc4e889d7060a276470387770ee21d4c33f84ff1ba6076c19582d6816b0194165852d1646026403285670aaa0b344ed8ae3016a2984139824d126d02d63f285670fa60c9c85c898e81331c3c33c80990a5a2d8a04cc70f016a026403285e509e213cc114853d082e0fa428985b908c620843e982cb0ace0c9c8398b24816b0264032852d016a0c1427884f3070e08a429e82cb00be02dc29d85138aba155485d438785962c8c19e87cb016f159c3e9832720e502d604c80650aba13c427a80b50e1e105c05b851307520e1c11290868a2715742aa85bf04ca0e947df438780ca02d43878417016e0cac04c802b05ee17742ae85e509e213d41d48461210e050c15580e518d620741c3834b139d105e27884f30452165205ac065060a02d405b809900ca43b40728265211a3f2473c8348816f0264032855d09e2155427b830505ae398484240b580ca02d43158f24816b019411480b481330194279870f0602026416680b70e1202d205bc0b700ca144c38780990592076c17b852d09e62c8c19890e510f21b344d540b58bca13c427980b50a7902de2aa856709ee13c403285130e1e0c0404c81ed059209c464982cd060614b42798821135a25fc5fe834d016e0cbc3478709082d1a3e54f8b2f05b60dd4559818101e9105e27b84f100ca0c0404c81ed059215542b38271060620845fe82cd0bca02d205bc5e509e602dc591409980ca144c38783010a5a1594278855509e6026434782cb0d9e14f41f384170e96252c4d689f9065a294c58d8407163d1d2e2b28555082e1d2c56d8a5316362c7c203893b049614ec57a474b86620cec49746cf94c22b8c591824d12960cc4497468f8132144c6a2459587ce14f204cc0650e1e0c042f2856709e215542798273059602642b3855504de0ae4289827300ca0b2c86a82470a5a29845718af10fe62a7c74c81d10d8e1ac434781f10b2a0b6c597834d02e621fa2cac5dd05ea2acc1ba81811e91144e032852d0b2a144c0309009060a01b42b384f10aaa13cc7c18a610d9e3fdc1608e408d9f01ac6b18af105ee13c427b824703da2b8c125824d160a2c8c07182cb15022a7c0b988e911ba3bc413f83868a27165403282f70a5a13c427986cf048e3f24387874b055a144c4ba474b89e213cc27b8b05149e08a485e90dd0a7a0f8c1f383e90046035c5728ad707922bfc57e8b030072080c580838b026a1a1c2038de88a2715d44bf897912fa0cec289470f860a0192367c6cf0f9206f440846cfa0123fdc03282f70a5a159c278855509e60c141a0827303b60b3479088e911ba238c47386cd8e9613fa2cacfbb0b2a1b3480483411fed1b3668f87d08b2b3eec195806505ee13cc182881b0aea165480486cd036623a4471851311cd1b3649289211246144e28982928b2b17946e445139c16381a04cca2d0a79019604c806505a2159c2aa870f04de43341a490090a260cac7fb80e7070a0df45278a8306360d8456c859502d21b322cac4f109e6039c1c28a4f02d223a446e88e31de2374c2ca86cf0f091c3e032851301320b4419584f10056024440b8ad90e1e091c1a48e1b201239e43f381b3030a3bc41568a708fcf249448e87e711e128b61f380b4902f205c3e982d48e1f00ac289809905a228b41a4885320121c3a516c099102e28b256ccabb070a2af2516c2d515b228b446684cb144d2b660158ad911d2130c0858f5113f12b6601584c5098222940858f508fcf17b47ec46cf8db6351a289c0990fc60194168855d0fce1b3c2898903201237041a4821d1815144e3f386cf0bba0bc4449809905aa1f8c16888170a5a06042898349131e0dd4833814905361f4c5528ad5831229aa3f3cad50fce240a56ac7e3102e026416a80f11ab2224c4ed806505a2159c2aa8d7b069209bc04e84cd13691f9e3f3889291db08740ff45138bba13cc27b82f10d9e0c6c1b081ff043a2acc0c18ad080cb026416880990bba019413290d505de144c1b190df11da240c7f9891a91db06cc3f3c1b513991c2e1f486f08a27019404c90cd1a2901961a490d70132205c29685dd0a26019480482d50e160c6c177872f8432358a385c0f100ca3f2c2b384f109ea0ca43858ded1d1e34fc0398227203a29841d487df1676102c452470b8aca03947df8e1b09062b4454087df0d9b061441c45139cf2435c81187e7057a0aec04c88170bba433416a90091ec61b3425485130e16276c0d989248e171794385470f836623b2385c4cd098a32444f445139bce144a29dc5b916490516036806b0de1039e5798ad90496294204cc09903b600bc40b852d0bba13c427b80e7028a0aac86b821f03da0ae46b182ef15aa047c1ba8e550a7643ac27f870b0f061c3c44984c513851c3e6e98381067a1c3c58a453b93b624940d988e8828b039c04c81db102e14b42b384f109ee43b486e8f13064e2c2427889d113b6263c27f870b0f0642e46e940e781321574278855509ee400407390dd2109039e1679001013214b40738d8b1e19039e0f382cf0bca13cc37880b78e1202d61f4846281333a7404c80b5059e14b478684f1028a045c39740b5821a) (ReplayFast.packedGroup 6 0x940568061161a04bc0018a77006a1a1c34980c90d5600fc07f855d09e2155427b84f5005e1f2408080e9000a03b40108ac500fe295404a824721ba16fa001c0c90d5600fc0308b0d025e000c56e802f15f60954562400381921aac0b78afd166a0374056803f00c22c3409780251d660404562800300122bec343802b0d92295412581dc82df01845868eb3158a06548118bd881932cd436580c901be03540c98afd14ee2ba4069c219051a358a064cb35015a0184586812f004a15742aa8d8f007600e401a8b3315d229dc064807307c6358c14685be8193009459a80ad00c22c340978d8f006a29dc01d8b3309e613d41e0842b167102b61e483d9079a1f4459b406d85223dc2030c06d0d9203fc01285e509ee13d406480d315d200e40c980ad15fa0814096817f165207cc13b827b14ee00f4030816f0056038403e80210342030a0b7c06101a62ba40568afd040a00e4064802514aa05bc3f44061815a2bf40698ae9004a00e403686c90326081409680c902fe2ca40f9827b14ee00f413b86a709ee13d47b8808500c203840108a5501d238ca0f9c0c90c6a1a742b285550562091c0b78a551c3629dc57b8ac508263e020bfc205007209e41bf8dfc82df13c427b824704960ee456e40ad82fe29dc0568a5500ee01b436480d315d2064c01c80c9166a1a4c012812d03ea05cc56e8e4b040618d4360869d03e606340b78b2883e702bc21d81c482df206c16d8aa8815b05fc53b822500da1b240698ae9032600e4064802509e213dc73080e515ba080c0b78265211a0b0c562827700f604b40c286350d3a02b20b7c4f709e2398456e80d315d201b436486a716363a641238f0900fe2b14076816f020905fe03686a7007a04b40bf802b00fa356407486cf163605d4080417f81a62ba403686c9032605fc064812d0d4e1a4c52a8173177e2b7410180e3044a0b0c13b87e682ff00f4112806d0d2613c427b802f03da3984164824714aa2c6c0bf8bdb1e6e04945628afb1551064e59a84f109ee037c06a80d915fa29dc52a8e610e1e2b741238e9881a7032459a821b1ac6034c06f80d515fa0a3453b40c987920322069c19305be2aa409282d91652204c0128d8f0d6e034a0c9c21b1ac609dc16c8b2905be2aa427884f703e61ae435b86e30d3e0c3c57e828d14ee064c84780b314aa107c2108e6116662b7483e820f16750c3e10d8d6304ee0b6459484f109ee082c56e81ed0592091c58d8377056501b6359806d03e70b7c16c8aa91652034e0c58f48819313c42798b3507b23cbc59b862b1f0501b657487e3167204b416d8b290da2009427884f700da1ddc4088b3b07ae205c06481d115ba00bc11081ed059238bc58d81f314ee034c06787e483e700fc27984f515f62b1418788790a1a2ccc215848d078d032675781f303e229dc2868277034603242158b32902301b416d8b29027600fc01c86d10452207456e81d11d5e07c453b82770346030c03e800d14aa0f244088686903b08a427884f7005e01d41e48b350d0e036406f87e594aa398457e4777840a082457e8777167501b609d803f00da1f94101820515ba2ff457e47e5819a01b401c84f109e61a1c1eb8b3b060a3e0a3f1cae900721acc01285dd15520bd409280eb1e920454234881b15fa081459c87e50fc6062453b47e58bba1784279806d019a3a4c3f286868fc7036c0c18687158a2cd474b87e29037062453b80e305223dc40c18ac4902f00e41048686902700e401b8ae905be2aa2408c0d916691f9e01c8add1e62074470247e5966a1f8e1e68b3287af0f241eb83d10fa33c6459947c9a0020b4a3bbc5b916791d2e1348e1a8e1f01f478446cf80fa02820fad00103ea2c6c123817901291b360c1818514d109ce13980410aba159c1b38dbb04e51a3e01684f709ea021407980208b9f3fec48888388343068407e45958fa6016425145138a262d0229dc41f0a2d14b629683dd07b62d2a296cead16ad144e5a7850d15d90f5e1eb83dd166d09ce7ca80b782b2056c6ac4099833e0c9a032c065013219dc2aa864a816b03940068d208133026405b80b511ae15742aa85bf1e1e177427884f307d23e0c378806f043a3fcc49584b4816f02dc13985b9169e02d427488d684e702d405b88d716c63c2c139438787d209ca126c17302d22a2205ac0b701320e1c04c80b5049a019479584f109ee437428981bd02da05ec4a38ad90946293c1c280e68a27019479584f109ee437427984170b9e3c4227fc55d0aaa1702126c0b7013209341398387837a204440987de84e7089c378424d816e0194795855d0aaa09342dd83e916b2251c6d78fbf13e6024c531424d80ce017c2dc87de83eb13c427b8f4e816f13cc0fa824d013213c405b424d8872149c51c41f583ea026205ac0990aba13c42aa84f300da01ac29e80b50b7e01b427984f100d613dc0328f2b03da15942aa80e503ea093478189f504e613ec2028ae084e729542048b34849b1594278855509ea10641d441f589e213cc51980b7837a3f1a05ac06d09e613c4035853d00b2018405a87df11ad02d603684f309e201ac29e84e9169d026604c8f0f1399026603280991e5613c427b84f3016a43743f187e50bba13d41f48f830de201bc10e84b505e611f45fa811f0042240c16889c303ea224c0a58acc816b15742aa85be8133))) (q (q (ReplayFast.packedGroup 6 0x1e6402b448d806613c427988150f3614ac02b4483808600243f3852d1e1e120c3828721094e2d2c53e8b43084210fa241c55d008200cc29685550b7e00243f384f109ee398484687f300ae05f40138ada86f307d4021804109e213cc3dd87b90f562bbc28986990a4e1de21bbc48305960ddc0b6868e86ef155424182cb0ca20b342f285650006026c2968f0f006215742df822501ca0de424681350fce2d2c01f80951a66324403e83df14fa10cc5a1842106ee22a2246c55d0aaa000c2df80e5044a159c16583270ca20b3436e87770fe6123401e8f97074a34ca246ca6d14de123453a477781a60b7c7b38a6886f3159c1938ad115962adc55f8135004e083c2468ab901a60b645358ac3006a0de46da448d804e00e45a48db506760cb443e4095807e0252241c09b1e1e120c3bb852d0aba13c42aa84f70b7e398416880a104ca01f47df83ff0919120e04d855d09e2155427b85bf1cc20b441328fbf07fe05b4241468f82fa2afa136c015006215742b384f10aaa13dc2df868f0142398478483a504d91a3e00a80130aba15542df8f0901ca0afc03a448d891a2b4436e8a80891b14b424186dd14f629f453986110ef1120e5658ac90d1e1de215bc16d0d1d026e124810d09e213d400183e707520ffc1248f0f09e60adc09a809b0086145c69e87d3083e11a42418ac902da2024556848d1699120e1ec843f1b86128204dc2b7026a13c427a800307ce0ea41ff82491e1e026c5a083d9090601741008229043a088c11387d3161e2bac56f8aff158e00e4013838502da36d204dc2b709e213d400183e707520ffc1248f0f0bba179404d87f709062b2400487d3092a2ab423587f88fef0f3c01d813500ba08041148223044e1f4c55d8ab715b2009c5fc8047030211a42358f631549026e15b82491e1e05b404d44838de2183c3bc409b828e0f3c01d813509e213d400183e707520ffc01884f709061fdc378860f102600fc078809b05311fde10082290446089c5888ae110362c02241c3cf007604d427884f500060f9c1d483ff09e6111c3bc871b0e0a183c4d486c50a7a1c2425081c5040211a423581810c6a3d8c0138aa6856f13c427a800307ce0ea41248f0f0fee1f4c5658483056e2d0a40dc385004e36d2241c16d000613cc69e846910122abc2468b54856f000c1248f0f07ce13c427a83a90fee1f4c5658b4b07fe15941e684470e2e1c7c4ad86e3102e29f40708e1b0532120c123820104522c0c5898385056d205e0c28c8e8fef2d2c01e80431c6e29f45a184210fed204e3bc8ac91682086610c8aac90231c3c5308a5b149604d4273820f008d1fa60c186268fcf04d40938aae8fcb11ac02347e3807600e457547d1969e102453047c98812392a3bbc13502662c4a387c0270046292a36ec035000613cc0c286dd038a09dc35e86c312b62ffc20f85170e1e363c0138ae1191e2b7a387c2011ac61fca36ec185130e2bda368c0dd1e951ae621085e28d4300940138a8a885f15742b28dc50186069c217469996ae3d4c5a3468f95962b443088abc8c4f03bc6e845958c4e105a2b9c03d00621594278855509ea0f940a183a9219e1062231c2291a6510065a78421168d0f5e0928bb087831b5435043b98bca13c427a8e1307510dde44a80a709823cac459430f81aa02a42ae856509e6145c69e841f086a10fc24687170d9a1a62158c4bf00c10a3614689fb098a2812146c4cb097e27f2125cb4d08422d12004c03f01ee0022124c5e508c1086e4ee84c313f50866235880883eb17742f2803f008612520d0c27d0db905fe4448065898a272a001c06516722cf433285dd0ea207d4001409581e23562032c17f012a019400185650aaa086425f84c3034214942b284f10aaa13cc795841313d627b449c85eb1bae366210cc56509e2155427b81f51e56192c86e85b915ba2bf459a841309d213c427988cf11a2226c42488890bd615cc2c88e23080209241bd8c9483eb15942aa81a1882605ba0bfc095000613c42798b3b034205fc78b84bd11b6149c470417f89e213cc25f84c5146e149c518416f85ba05fc0b741a196760254001856509e2155427981a114aa106c0bd81f309763c520f9c4f109e622720eec4e902f6226a0d0cf2b012a183c2ae81931f7e424a0c9c5550aca104a04ac095167905fe25f84c313e102b621c84bd097e239204ac0030aca155404a8677015a131426184bf082627c2056c67700062ce42b285e50aaa117c25584d9015a106c0b7c2dd11aa12ec45140ad8bca117c59c8df10aba15942aa84131f2e10ca04ac0030aca155421c84bf0976104c450400380062a5c04a88c3015a3cac0b6817b158a165452a40ad812a20144618003152e15942aa8a25099a278c056841a81bf232c26388988193132426589e6815b1f4c0b68ac4812b13a459a4061941a22dc2658a0e805f00f43474003967202540018f1d015a2bf406d8061161a04bc0648b371cde2aa4075802f0205032607f85e50932118a056c095000602b40b98a54815b02540018f1d02ea423458d409580c22c3407f8211041a2bf43e48adc80072cd40308b0d025e000c55480eb020200bc06f90d715f900be0758037166a0184586812f004a13cc27a86a50d561ac46c783c9079a2ccc7d383c28007018407f800305a9002627b84f50056434a001cb3501ba) (ReplayFast.packedGroup 6 0x1340ef82471e11000e09b8003005e117401983b90aaa159420c4033806601440968047000600bc1f280ed027a3c6400490ef0136041c01d80571b221b9c35584e916022d345a8847d009e12d4588860f070a084417f40ed81da1ab437686ab006601440968047005e13a45808aad169a2d4401b8df121de013c588838504220bea027c051025a00940018595169e013c0ee40ed806601440bb84e900f22ab202bc003005e01443538d91006611741dc83ff00ae01e40768107001213a45564107806613a456440ed805e29245238e6f14bd015e34986a701d900ce2ae8555008e00cc2df404f808e00bc001855d0ace13cc27b82011e3e15cc7ee81fe806700bc00180330c56105a019c13700a204b40128047000600bc1f2845d0aba13c42aa84f30b82189429e805d0402087402785170fc600cc3548635038e0f3402b81071621071e0288b0f02ee041a019c13700a204b40238003005e11741dc83ff0d821c6c0198447079a2bfc587838502ee0732019c13700a204b40238003005e117402b8b0100662c4209bc04700a7037406d8b00809f01440968047000600bc22e83b907fe107c02986c10e36013c02b8b1116020e1406d81cc80a71554001802f08ba0ee42b2841900a204b4018855d0d5204dc0298432826f1aa42aa8003005e11741dc85650832014409680310aba37c421a805380fa3564074810280a3000c017845d00a237c454e4051808e000c017845d151e036c1dc83ff0aca155454c8419153613a41e684470e36014404d817d00122a4c543812700a60e145488aa10b2a2a7c1098c4705921a82029c003005e11742aa83b90aca2a6420c805101360024543812700fe0ffc0238a8f01b62a6c1e684e9088e1c14362871f0dc6072c0c0818914ce03840618e1b04ee091c1594051800600bc22e83b907fe011c54780db15322a6c1e684e9088e1c14362871f0dc615542b2841900a6071c0e68051024e0ad4543827700122a240c2818714ce2a54070807d085d014e001802f08ba011c54785550aba0e145488aa10b2a16fa023c003005e155422e83b90aca1064001802f08ba014c02384e91535011e02984e9026e1b4409680530492423427b84f11cc200bc5708a7b159200d45a68b511be216e48778b4f041e0f440234137825a014c124908d01ca000c09b802f07ca117401885e5007a01f40698d5901d203f409e8f1900ea1f8c8778201044e076c7a283cd07a22d3a0edc12d026e000c017803d006201f46ac80e902021ab4376908b03b6014e124908d01ca13dc2788e61000600bc22e83e50062179402980dd0da22a6c5708ac9007a01f4069908b1b2235645768b110d5a03f409e8075044e07845a74053849242340018137005e11741dc83ff03ea2a6c544821b14ce061413686a312b61c1435e81c500a610fc1878421153109b60c28003005e1174279881717fe14ec54c421b89ee13c47308003005e11740fa8a8b1536092484686a1026e0ee41ff83e50062179401e807d01a6422c6ac8a8d152203f401c820302663c6454c83cd1d1907d60728003026e00bc01881f5007a01f48458d5901d21afc0c09023018507d6124908d026e07d427b84f11cc2000c017845d01ca00c41f28c6b05a907d6096803f0086086c0fa80eb0d7e1b3456a41f5800600bc22e83b907fe2aac5348aa5079a07d2124c4f709e23984001802f08ba0b5a10dc6d114f62ab40c48f3284330f346c741dd87a2363a0edc04d01ba070417d8b10826f000c017845d1b52026c846817702fa2a4a04dc003005e117404d410989e213dc78f8e610fe501b6071806c81db2c2c04b404782ce03b47a24033870a0732017c0330aca155420c8047005e296c20481dc805f011c06e800309e213d42aa80330aca10641d483df07ce0f241dc8f0f026a00bc250873113521b04084817b02fa295c529803b059e2042084c71d01ba0734223840914ae00ec40881db059e04241c08a52805f04d4023800309e213d42aa80330aca10641d483df07ce0f24038805f07723c3c01884f308d200bc3ef8b470d321f447b1889f03020ecc2f1402f8aaa159420c85dd005e08541078109026e18cc0bd840903e6228209bc2cd0fe62b7c23582df154d042652582cd14a100be2aa856508320424787802f00461c3c16682cf14a2294c3088381026d042601d8a57021205ec7fc87bc805f04d406e8f0f1b1e1a1c3988693094e00bc10c8f4105960ada10ccf0f1e2d042652b817b081207ca017c02f0212295c10c8a78821311a42aa856508323c3c23581091eda291c534821982f61f22084c5650aba10cc53f824b04363c5a023c00309e213d42aa80330aca10641d483df07ce0f24038805f07723c3c0188b4b14b22d3c5a08135004605ec06b803b02120924023846908d608645568b4d1eda37b2124c215041e2c441668ae0843311a42358aad169a068c7b1410981e603c410c8ac88067000c01885e50066033406e80db0da22c0401e807d1ab20924230803d006201f46ac810904d90926124822702120a62019c5e5006611820fac1850d71026e0b681771511015e0bb8a9a8067026c2ae856506ee00bc00487d3008607d4793843307fe0de40198a810d3210043fa4033808600243f3852d1e1e120c01987050e42111c5a58b41155a11ac2504033806613c424685270a52)) (q (ReplayFast.packedGroup 6 0x37cc15141cf839e07c20e1c12d0385240e27484e719e523de01a8bbc822b03ac08a48f186fe254a095c0370255077601d81dc87bb0f7479e48dd897a132c466489d8b02364a44ac18301e912061f08481109704f425a48218bb60bc240fc6b11e912076320855f0aae18fc33c867d8c4a16fa21dc64109b903663328678812f036433e863512b61a547d1843b012d206e29687de8ec331ec1028c8a8b0b3efc69085851ef51b9e09990d08d9308547fa4683841a360437286e70d621b247a3811080a301440bc876080a31a0c0284819984606245e64817830e06140c18bba902b06140c18bc2902721ac4138151110d20464088409080a2e9a408cced08162eaa404c20d042231ba3fcc8810976221a3fbc5931da91d4630187508feb054439b8d1d1c8e340235cc4f31d89033611780cc8d371b6436d86b904a61a6c14147f38af2288a3f3c0f31d011f96339858a8c4f0f6431347e38aca157421945038a0628a474d47df87523d8a3e9c13510311f463a0854e8f9317bc71847bd824e04d423747ad9792062460f479b8b9e23da0d6c1a9035a030426c479981c601d23c6c78d105e418447a478d8f1a207c43a478d82920544461478b8082087403a478798ee33da3bbcb9f02e630620b1c5ff02c51d5e014802700462e3a39fc3ed190500360068f9102c91c86614818917a11c7e2bd86b88a0f0d0c2834715863209145324711848a398a382c70512651c3e118835b062d1c164a081bd10951be62f3845f0ddb0e6400143c789ea0f1c59546e381e6057a018c5a9047a0d840fe8e790062365c04282a88d1b0cec117868c8dbb088c11482d4877707f41dd46d3a0d61182368c60d0c1634f20c7c57f0b3e19cc2dd415781de063c0ab46cd8cd635e21ddc5a71a620eec060836d055208fc11d802102363fa2365c35b1cf91b1e10f82d087731b14394871507660ee2362c4bd0d9a1b1436387950d951b3636686c70f2a35a44bb89d51afa19645048a19212a06dc48f46cb8cb2196c2fb86ca8d9b1e5473246c58d8e1e5473b84bd1ad22904366865b0b32165c36246c7a0761e5432d85990cb217dc6be804f1cee35a436386d1037a274a368c7950df20cac1de865b0b3235f40278e77037a26e44ac803113151b3e0a78a2e8d8f1b1c46f46cd8f2a39ca365c5990a62259c3c58db912c51b1e45888bd1afe2192362ca1b12f635fc50545c5869a0cc43c34217842e3fb2253c57f0cee17121e0c4a7078207c235cc63b20fd0e5e2a983968c6317ec31846ad8eea1d5c6fb46a78b223b522c3c587046e0d0475481eb1a263f02351c0f3033a057204ac16f01922892016c02d012909ce0168272816f00b405b46a1805a438234fc02d14751a660168e588d2700b4742468f805a401a343c02d20110e8601683a08cdf00b43ef466b805a38b2317c02d1c55114e01684528c5b00b46f64611805a356a2cac02d1ad515ce0168d5e8aa700b46ba448b805a122a29dc02d1a550086016802080eb00b403a452d8c860582095c12b0fc909d6016858304e914ae32090448a5306346ca41298252044228bc6050cdd086601d82188a2718dc39f435986b225ba287c5eb0a1d139631d90aa891b16842464249807609221fdc6431c69032625f80c881770fcc05d41f98b5a07e205fc3fb017d134619d87ac80630d8401844a781a22bda1fac4f507e912462c08ee0891b0fcc80244838c7619aa21fc0291e450f261318c008433037410c41f986e208ec0fc83c9055103e617a82ef01f23dba217c5530ab210ca212c3e7074e14f220bc2b91c3510067f08df9044e16042d083f3203a104c07283990006354c6c382c287bf10b4214856e87a304ec7b28bd487933f5c30381a305e90ee62cb844b07e20ed623684e508490ea63068e5a84930f4412440af8d3e1c4405780070769033e01180cf0cf90de621586d286ef18342488495023e137a187c3b308850bfe06085af06ce383a15bc5ff0c590ace60d817317410a6600c801d02c90a2e1a082d084db0e1465f4249804e39ea05fc23f017e023a10dc57d1dad07d6178828b05e5078606a84210165077e6e785310c0219d43178dcc83b7167c2e041c79ebe28ba0acc57f0cee1932076c35b01d904de11b8d78820f17dc77940fd8b3a3542076c2311425033619a84d08137347467f835d0779013e2bf804e80cf08f41b08ea280c700dc6ea4031847a39e46bf81fd0c1632643c6402d967e018c016803100ce119c75d846480af177c23240538cea1d8a028cb7502d23012027c6770c950136020803d0ada1584154404b87be41c2023c1591f2900ce22c85e6805f000c1cc89f68057000c1cc8f1080133ca402980dd09e213dc0158e610da21b3c03e80d315da0024019802f012a0b5a019c4f709e239845708e99048e3002017c0dd00a6000c27b84f11cc22b8401784fb169e1b44069803d005601f46ac80cd0bba179407e82f5044e01f401585dd0bca13cc27a8291018610bc0d38fb11a560504249400981ba13dc02984f11cc22b8436880d315da074401e802b00fa356407486cf0096013406686c70d961aac0048e8b155900260158008805f037427b805309e2398457086d101a62bb40e8803d005601f46ac80e90d9e012c01786c70d961aac0198aad0013002404a8f2d02022a6a019c04b009a0334745402f83a2) (ReplayFast.packedGroup 6 0x19ac21e848c815b160c44e8747203a0e7c1d2825d04722afc16b406180c2153c056899b097e2a5a056c54f015a2ab40308aaf156e283e50784bf117d2ade55b8abb837a232a55cc4e719a92ade25f88e906a217dc32c878f1a1a0d4425f80c91d92236c55d8851045e38e42ba84b7207a2ae2056c54f00c22abc19788cb0a9e01840568aaf065e23a455b832f06a203247e98abb9576027c55e4abf821604340108a7d1c4d2af67fc8e6d021a3ad255dc5f7203a22cc1dc8ab9954e2382056caaf015a2ade19788be815b2abc19788e90bee0d4432c87910e6a0cbc0648fd3015a344c24d88db0bd63bda557c9c1097e2242556c6791bdd0186030854e954f14c47fc4061897a132c43984cb097a233425e8aad154e01841a88331099612f43bf80c90f1e3b2433f8dd311892ab633c8aa7066237ba553c4cb154b12f444345e386a2053c4e4454f954a05fc2a78aa90bc62a9a554caa9144d178e2f18aa502fe2ab450680c906a21dfc3c7867f1ba63b2450f4aad898a22e4262817f06a21dfc3c7867f1ba60324555cec9119d2aa626288d695430cc455045e38cf22a9466b817f0bc6153e50a89a5144a28fc3a0854f11a9178e2f18aa79332131443a45e38cf210e466c84dd030205fc26c80c90bc605b42628a2706a227222f1c3ff083e04d445c849d0bc6334a552d04702fd2a8619788d4953f0cf454f417f82fe26f254fc33110e920ce41888350a4e20ca54ec5590ac2170254dcddb094628ba54cc9d10b81019603289bc952f21f454ac4bd10e5107604f841c952724fc2618938819f033c5bb4a8f8b3a2a3a548c8d71156165c46a8849209a235a056c0ad11912a3e54490a6951b000c205840514b11a6e241869a92b325641378239072d0dee674837b19812a2e1f485be95130fa42e14a8787ca105220ec58108392a1601e8043086127be1f689ee9507141438a4a8185760af403a4a7d857e0b0403a4a7b8b4602e472f4a799bf2189453bc581206129ce1a69074883b10742e04a7187322272537c03f035520562748cf682e705cc60a4721902a1c8240dcb8d10361f0a536c0f71d0101e603c86a5022b1ac408a4a6b868605824fbc3df010e0bb2350c23b0d410f1e27983c68d47021435141d786623862043c08703ad25f60cd89f682af25f40ab4115824a04524b1c60712c5140e111850294d3168c8524a679bca32c2532c26903b1293e7bd8a4e94c70d3c84841b183623ecc07b802092bb25744af84c312d1257626484bf12b9276613689d91945296e0cf8eb882af15942ae843480f701ec0ab4a5582f62eb2528c887097a2242527c58d1a41292e51b84c5144116be2d78ff118210e3e02180210aa60e3c23241d7852e075a511c1771445291e1348d2500d607b2491c92319120dfc65e44f589ea13cc2b2855d2141291678d8a3b145a312a520ca41174a10145d44a418812102c675496b899612fc4b54a3b82da05ec5c54a2f82da05dc6034a2d82da2b3a514c17d02da2b02511c17b16f1286e42c8ecf10c11b363668ede92f705dc4bd497580fe25d250cc349142709a416a49f982ee27e2488c0db1221282e0bc8175170124d619983371fa624d2504c76303fd27f661c818b194527e60be8c1a93ef0a6c6ff417382e62e624fac17702da30224f3cfd3107a0cec43e49db82ce05d4631458d8b1a097c2b749d986fa322a4ebc45d082927560bb816d02f62dba317c62f1d11241648284cd120a130c48749d382823eb24e8c2911a7d148e2918deb0702322a4dcc05f00b612d24d6c82f105320b425d8828935709947df418993562f4c0c48c2a935706140c18bc68f5b1eb40c28183177124ce4998c5493530ca41a4498f982a059c62a40c9812a03224c5c17702fa05b46024925897a20b2484c3f30b12106230dc61b124906ee0be81ba920b24242628904925b0cbc19e83391259261e0bd817716e1106e2aa85650835037e18d8348819305bc06f88c2812b032404a84cd098a278a47bc03711ed25fe6978fda91e723cc0de8a8491e723cc0da898480e701cc636424d849a29140b38a48837705ec0b68b86819f06ec067497d9be21f8a067c1b3019d25ee0bd8b7a819f06f406741f7813a027c0fb4979836606f43e7497784b2099c2b7497581e605924b7c17d02ee05ec5ba43e18c823f6a1e2c3e1078918d60b386348c370e141bf8cb88c3318642e3861a92cf05dc0bd8b7e819f0dfc067481f903e1a92491c38506fa3282067c9231e66033a219c5950865258e1b282f092b315647f74397872e00824a9c6251f5918d60e18d391b2104be0978f44819f18d406748f7807623da4a5c94b030e060c61a494b98a2062c60f492f81b624ba4a0c3e11b5524ee7a184d71b891bf62ad90b687f3181c17843c388620fe41e14695806e24ea31ac38506fe305a067cc1306fa303a003c0290c6a1a542058f8f000e1bf2058c0cf12b602c249dc03b007230b249bcbe3031230e2499c183187114a62948bf10312310a40ccc270316319a3ccc03d0f31205e40b8819031a062c5da492f81ae03745ca492b81ae03740688b6a924b32141be8c9c8fb718043ed492398620df461a492189d232aa070c03d01c201d248fc4e7195124761d2807484932edc5e282491779244606b80d116d116a62748cac8a470aac1c18dea854716a429141f1847e))))) (q (q (q (ReplayFast.packedGroup 6 0x12cc1bd8a788e3f2adc813902a82cf306c0b38c628e1f17dc2fa8a108de726f426189b28d97253c4b487d112c91aee4c884c313311a9e4de89bb130a34644ab44838f1e131433f84828cb70cdc4e5431586a20c5432d42ff9a9e0bfc0208a808d37022c7378a5a8c5325a45a9893e8b93289468c897089df40d44e583371309120e6e98a1e866728342628a14857f0cac199832f181a24c207ec17b174102d607e86ca811719a404580b51172230c24188d70bee1edc44484b30962172415f8a810cee212443084a71b5e40fc116859911a2226c3c984ef0e3d172646b85f70f6e2224155818111aa0afc540884900c221842bc903f045a16642a5c3550f263bcc2e4869a8907051c05a88b91186112c46b85f70f6e222404582ab030212cc2588a7d15022124430903f045a16641aa87930f1e358425c804f0a82152c030869a816b013c05a42bf857e29f43cc8a6e84e342340728ee3179d02d604582710169115e71b8f2684e312c42598a8514fa3e4c04a40b5896212cc138808b08ae018451d80b5044a3c2405a8e1b0032087c0d783631f3a0d246658c71196a33445f584211efd0dee71b8a7c84e312c4259837b0116115c0308c0104e224b222bca7d101e0e06262880486f7022c314837b1bb6117420a80c886f7423479d8c0085170d240f182d484eb3cac2514269957e1dda07ecd0f0e1d022e027808b019237e42c08d410b861264292862b04d1022e25984990c52254c04588d7111222e446a88c3124617dc225834b0cb21e442608da7113611b453b83ab115603f41d988d0811718740458a2f145a3c6c01940b79ba6233a045c04f0116222446b814711aa02dc65886bb06fe0e0c67486f3063621d205bc08b111218a405b892301be0e0205bc61d0c52022c46a87b71112235c0a3827510ea190c05b8923063600cc169427583ae120a045c04f011509a653389bb139a26f44e386a7136d02ee33b858a8117022c134806119b209a404580ba84e31f6c30f827484d3022c2c1826906f618ac6b7828b04e10dee291817e851701fc1858d6f20be15742168d431ef909a604585831a8209a422e80f3059e0d0400d829902ca427c008807f12b109a604585c30c56376c134828b1431022e314861d011609d41c0806484eb037c1a48fb30c8602dc60180331505022e30e8629011609d432182d300662f9c05b427585320dec0798165002201fc13a437b92de00bc03f8165103a3eda045c58306820dec07982cf02ca022c03f826e86f718a450c8dda8177037c1a48ac108b2113c22b87c30192128c70d851b01763e74182837a95830c6c7d980b71dc92afe0bc817516f92af60b68c629577386c0284435953a254c21a4ab7930a27341ad8956955f154c772437b996233bc1bd89b68ab315642b085ba8d4f112c3534aad92e627341a689a68b2b16541cb4aa99b4241ba54bca27029e269a02bc05705e10e061c08cb5070a325a548c207042231e2507c55308c114de33583288a6b14dc29a8074886307547a743c3878610c461944358ab215842df43c38b4210d461985310785279e29888ec885b18042f34289885a0a224d8ccbb190e0e1464f438187060e0464446218c42179a4cdc55b0ac616fa4c6c98d030e060c61f498d98ca062c61246bb99b20e0c658407b80f61aec7ba4819988220624bfc919098a243249ac5531c860082218c3e3086124b60bd8b9e924f2aa451f43c183c60b4213fc5f3142d07460e8827f07811fe627487f88097012c80f8d3c8ff3247c2738c8104f62fda3bcc4e70ef11e1e8408f088ef313a466e46158bd61852007c02b001d1a361828e63048a252232ac7f9099212fc4d8462f860a398c300905a801f40ec007454d954215322fec5790d19120e76c88ce876b15dc1ce4335866a0e7e49689e6866b0cd449a8927067e263219ac86b107e0cd4448425d86762102120c19f03323ae211ac4e709d2333a0b8c235004102b627384e919e1018681989cb12620cfc444400f80c202b4064825d02fe003c554817104821314506893f0bee2d4c4b48d0906ce06cc48642419552032445c88490bee15e4120867908721004548424181920ed476488ab119e165c2f68ef282e3190c11b874709b2335466c83ff0cf2183c3bc8cd0801f05fc0648a15144a28fc2fb8171045608dc11e824104861bf44a28971074e0e7c156903f146200843c984ed0aea003c2418f09203a28120b8cd43120102b612e806102fe03240b8864306760cf442488c311ae22e42fb80ad1d52112c455814707730fc439c865482e303243218a15144a272c51f88d5089617dc19c8171128a02b4717828d06960fc439c906484bb018412e8aad157213641dac5a10c86032444e87471aa60e7c1d2866b091a3e1c37c425d80c20ee425e84cb04ba221c3c384dd099612f419d854f108d09761dc84cb097a221c1dc84cb097a032445b83b9067619e40308581099612f446e88470bee38bc12e834b11521dfc2cb87930f221c4c6d383b5118e3ff435643b59d52190c2fe80fd0b3a3b7c4bf83ab08920fac1da43b9941e2abc1dc8aba8a9f3aa40cf8e2e87730ee4030878709b210f620080c8877312fc474867900c212fc064825d11660ee41a583551a123bc21dcc3f10bee112c3628681077212e447081470bfa18ba12ec643113a1d1c056839f074a) (q (ReplayFast.packedGroup 6 0x47408b843902ae07442a1853f0af215dc2b8817f0df602f20e8c3370872055c0e885e914961644399817e83a317a480681fd1ed241a43b8867f1ba6191c2bc8704822f04740458eb906321d647fc803f022e14cc75a85b914f60d24388411d866e3af407687f30aee15c405fc4c5017b24fc4f18d13143d022e05e909b017e02f445c808b0872126446a8371212e135c45588c30896130444d811d04ea234208ec593076604743928ec7119d046e30380c78d0e1b3205fc0bf213602f205fc0bd01160a9c03980bf02360dac2cf82fd0652156c11e824304e2031c545884b0351046e05e8371017e02f404582a7137201cc17e81d10692096425a8fad1c2e0f941a4859f0c82425c303811b049601447a080328497029c0c9878082370b0c1258a8b1336046c2aa808284b304f40a08abb0351074604580bd0b06167c84b860703a236c415c81a31516096425a41d1811602f405f8275078a181c84b858309de167c32082a7137201cc12581a3027a046c25a8fad04fe2a2c132826305fe29d456d8b190e5e2b9c08481d085ff00cc4c5424b83523d64125411b8346046c316803313a909fe2c1859f127606a409e84b51f5a0f945458d1704ca098c62e8bcb18b6318462c8c49084213ec4ff42758c0e385c25a813d04b3050c1784083814e348420885810106104a0f2c01f0afa07942b78d1107f902fe05f808b017a0dac15390970c0e39bc17881431fd612d42518a87019102fe05e8371053202f404582a70872167c80d82fd0c0e09647378f9d017e17c42f98a1084b302f40458439028e167c14c801b09de0a9c039849920360bf4303819d1cde3e7412c8349017e0ccc13a8a25140a28dc22583f1076611b470184b884eb17a426289fb127e26f451083b309a2330c3c1837d1c9d09666d880bf049707fc17a40bf9a6204c424582f0817b022c21c84990302055c05e88b9017e15fc46188891c76075e46b844b10ea0d4473b87910f1e369c39a8d0d1b1a075c0a981550ca211b41d587b50f620cac1a387bd1092044411786b30626173416286130cf614941d883af11a23ffc45541d786a2280c71c8f2b109102fe05e88b911ae022c153843911aa02fc44486790192075c43a8f9508020d8c6bd84d920ed075e1a88e570efe233c689878f109219fc26840bf817a022c21c8147017e22e446b81571186112c064901d077222aa05fc147011610e405e88d50bd222e446b8157054e12645e788c30a8e1dbc3be86130a4a36cc4678dd3065622240eb82590a9902f605f903b017e02f4045827e817f022c05e824b04ea10d417f82a7137201cc1a382c3017e275422e8141059e042c34f8f610b2910d62bf863f135602841328daf01061e1c376841284eb09d4153807304ca0d247ca82c286f715fc15389b90869092e05e808b049615fc1bd82ff0b422a2c25a814113a90dee125857f0c7e0a9c4dc837b086b029c6908e29002e005421a802f0d321e621bdcf2b049719e454484b50282092a13fc679157a0dec27742758cf22e32125c67913e9055e2f7827e817b022c1538073017a055c1258d4304e308f4831425981160a9c25182591a85092e04580bd2076075e33c817f151238242914157817a40ec0eb40bd887a0d0c05e843d01161194153807306da0d1c16140bd803610f4045846504e215fc15389b9017a40747d480f304e902f62bf808b0c9616e42d982710c7e0604125841f017a0674737892b02ae023482e8f7d01d203cc3698b7712f6259c25a854b07b6048c13b84450e361c5c35486b512b6040c0598111175d02f614c801b0afe18fc04580bd09ea152c82e80f316ed092e14c863f09b23e746ed845d01e629040b2905d13ba02141258a7e817b03040d89055090202f2232c43d0afe022c1538465033e066c30e85a11bba2a2c5e784b50282376a30ec43d0afe022c153871f086a0d1c30e471f81160a9c232819f0656051c5e78ddb08ba29044f9899106da346c4ae4465887a15fc31f808b054e119421a802f04ea168480e83f3149d09d626c82751bb5119621e857f011618fc1538bcf0e3e168454584b5028200bc5bb808d0a963df40608db108c91c7e1538bcf09b2376c22e82cb1482248c4d944658da611945bb84b50a96050c2d190930a060b522a5c71f155910f604581d70cf20c6c0bf8805211a10f42a54805951238244ec479989b228ba17fc4d91475075e04582a70cf213bc0eb84a3069203f20ebc6790b060bfc4fc845d0282075c7d687778ab2104a17fc5830cf201cc0eb82ff1a26423434dca8f0b81075e33c8147054e2f3c3e1845d102238f44f989b3132227c40eb89ea8c3b136454d443588ba050421a84128a97136452a437b9d52018217fc9d70f850296118834d19f9022e4d0804f014a235446b88b90bee022c0c084b309620dec42485790c3a136446182ff10c21664116888900c240fc156854a8c3b022c05284b306f6235442484b10f6e235c43a84d911861fcc260886111362a0453c41378c4a302a052c1370eee190c04580a50b0213642d08a79203a12347848df11ef5029609b87770d36022c30e8b8d1c363efc052879909b1187630e903913aa11643438ede826f1ddc34d81368eef013c34d808b09b20dec3bb4799953a41bc2e180190a62427a3bbc3491316117444e80c886f7022c26c80c90962) (ReplayFast.packedGroup 6 0x53c05f411b8bd2184a066c60b05460eea05fc74121860c5205ec5ef1cf9022e3008759006639b2023c04705fa019445588b9008e022c46183f1019a23441f8844b06d6181c84b80bd017d03361b588c308961edc27986030ea223540eb84c1113641e44678dd30efa1cdc25c81470a6e3b7a045c065115622e402388750116234484d83711b9a10e446a88891542230c260889b019a15e42b8906d109103361f8844b0bd20a4c3c1877d0e6e0c4425c408b808e426c032804711aa0dc403280471112022c6e68439118617a4260889b20f2233c2b885c50199031e1088702814b07e405240b99e0a02961b586070d0e35ec76f89cf0aa50196032909b008d019605c80a5146e0194023836b142a2894225859f05fa181c67d8a05017e0fc405ec147033212e412582f480cb13bc05280b9146e011c4d28a25029e28542fc880f0b3e0dc417e8dcd140a019419b843907e20ecc2c9873d0e26368c2138515218e02a40f78a310d420aa2052c0470c0e011c052836b03ae0ccc26280bc817f273c06340bd808e02941b589cf1af61a1c6e684391ae605fc05c859f0c8228844fd8edf017a154c335878503ca368c8638a1e817b340c6e984d1017d029605284c51419029608d804709de02e405e82fd06e2167c67d85f3098a28844fd83b30b26032405282f705e23b0c08781a303de3e946d8844906924124768411b808e13bc05c80bd05fa05fc1b88641066617cc08e811b05ee0bc4761810f03de131451089fb12d20ecc2c9834d1f4a0f1c22485e68237032426280a5944227ec1d98ea70a4e149405240bd934210e205cc0470172180c279864105fa179c22780bd1e7e13bc03240b9808e180c27980b91dbe02f66bd836b0b4a180c08d40b9808e268421c84ef0c0613cc2cf864103020bf42f384490bd204742278f3f0172191c6818dd30af202fa05cc5e90f0a1e0c3be8da70e6e3474262827f141a200440189bd13f60d3453985f31fca1ef42ea82c5058e053426680b90af215c405e40b98b3608c431b874307de19ec359811108e2432405c411b8236071c2a9424b92861cf20ebce2f00c1071e67c81fb03320bd205cc6470efa34743c18da70f0a1b6c11884c5050a175483a8a0d13f61d0c2e9842308e102966d98a1e80cb28544d28a2512e2272c502814f08960fc4052404780ca3bec02388d7011602e42c8859911a2033613a88608173011c45c808b11ae019443a88c30bee22241a886591e56092c21c81810afe075c24e884908961e446d390130f7a1e4c6d187b50f6e1ec405c886104ea23444f7889b0d26233c293865d1e9a0eac24640b98cb21e4c36d87731a8e1bfc10380d11721019602388c300ca235c45c85f7111202e44248061019a1df467f8547207e051c7ca8860819b23546e984d102de233c76484388173011c03287b701160d040074065808e235403288490af221d43db88d711120d4406687f30b22165c43088d1077622aa032c04710ea235445c88d71186222455083510efe13043c7889b0cfe013668980b6808f02e402383431dc60c22023c92701720c2477783090116096405c864306fa01840328273047a011c1b383f521463e543a383eb07ee01340a382ff038e28541298a24838f15e419984c513f6165c6fb839d090610e429983a080cb0bfc03282bf071a28944b8844b045a0ab481f87930f1e1b646b081c70a82125a1c6c4c50c510df604582591c5e153c2c38ea90696051c0cd86591bba1e3c6b0817f066e0cf42414337942a289448b8a04861302e477d80c885ff2514262893e857f285449e8b5312c909662f7870f154e10e2129c44b09721a043ca8df71b323cfc500416982d236fa0e8c32f0fa1055e17b8948817302e40458157134e265c1298ee3009e10e412c8f2b12523afc4cf85eb132e074413a879310f21d4c6d18527218e13f4538899484b33b8c1958985134e17dc4a7903f0f261b647958ebf1252267c2ba822d055a125a129c1570d7507463ea8d991bee21e41dd8994838f05b425c41578172022c12c843902ae2a5c51381c71dc60afc4a38ebf146613b42ba825304ea28e429381d1113a34f42464253845e2734197854b12e61b3c15686f70db2139412990c1140d0afe1a38ee2838f289c26189f282af02e415f82590872055c05c82ff1dc6022c75f8347038e0ffc322827506120d444dd89bd126227144e3814f0bd6149c2a386ad0e9a26dc53884fc86130c240a783370d9e36945018797205d0cde49887d112790c26506893f143e2884267822f0aea17ac2c885270e8a40f432b8ea50e0e1d341c683ad073613f20e3c54b0d4e1b2c2cc82311cfa195c37d878f0dae24fc50f8d0d038d0bfe05c82590872055c0458f2b05fe09d4379835115260c240a786cf0986280c4f04309845e28846b4878f1a1a05b418b42ff8a9625742cc82310de6195c37d8a930dae3f344f1427f92d225944b0814f122d09d6305847b185e0a8c1dd83e31b5a0efa12cc0b90116092e33b875883a3285c513844b140e0fc43ba8a43097102e605c89a5023b13144cc41178bee15c477940b989de045c50a811d06da28fc05c89cb0cf20d446638a69069102e61b6880f142a022c30087591ff236e418485250a663ad42dc8a370d5a02e453d8a0507860d24346411d947e13bc2e44117924e045c1b6811c822f))) (q (ReplayFast.packedGroup 6 0xa1c3bc87f9097e0eb44a6835112d902c609480a500ca05dc1a4864900022754167810d021602cc0d481c9019e01cc1538481096a02c42d982c31ec210cc26c40b3800204a40bb834913aa0434052864901660194067c4d9203a103c14282ed0992195424d81d0816701cc15384b50ed202c61358a8a814b04a40bb83490ce61372025c25904a60e442074001875204a40008085033a34a45358177069219e432f8ede800b41bc2118fb1133500060528343025219241e2813d02ee000425182a712ea1182000c0a5068604a432483c5027a001422f846105960b3c079810d1eda13740c0819f00ca41742d88c4d0b66012c067891f120624ac3bc81b90162000413e84e917c902c648880b109ce0eea058c25f09ce05ec5cb4005814a0d0c0948649078a05dc0b08065000a03cc82e832b0b4606f44eb8147099226044da8d1b12a100160cf8181054e01cc73783c5027a0e8401a86d3096a048c0a1824b000a16e42d982c312ce24ac4bd808d04ee08541ed816509b203a420f80b301621a7435486b50206119209ec0fb05610016002824a81bf246c47a835111f902960948679027a06640bb80df014a0b2c1fc40cf89d2186a052c1290cf2167c0bb8349063a02947c084a3054e0c42052c1290cf204f426b80a50742119c6db8a2312f6108414640a582ee0d2409486790cbe3b7c227813d09ae056c0cc831d01be0a9c4dc8f9d0aa60e840eb8a2307f20b240ec80a5204a25ec4c3842104fa23c2002c0cf000904f60bb8349063a136c3a38094825305dc0948e1b072904a61518273023e04a4769837c82530a8c13984d9025204f42408fad155109ce13982a3076a06a40bb8daf07190ed61d482a302ee0e540d080a6871b0d8c1a44149829605244c142a3871a0a8c0bb8497072b09cc5c6439191fe23e424d88fc871b0a8c1bec27302ee39a41a44303953a41ba151c3a909b909ce1d48272853f33842758ce684e709cc14f8daf05450ac626c85a120b90a8e03281bd0ca90a7e1398065037a076a139ca6b09ba09cc0868f6d059605dc4b1834884e705dc3e1908d1f02128c035849d0b861674212851a8493067c71f42138352386c20782b109360a8a094ccf500c9000610988f7025204cc3b6827d0dca1bac12486b1022200041ee81dd17e509ae2d084d8834313d403241298266097a002c3a116ee261c13e8129042200140d040c78d2a252c4c6881907b204d4063847f08e9097e10882b5143a0bea0fbc47d08e104a64c3821116ee244422983a1056a068436f80770d6a04a421d4177868e05dc33c865f0c820364135826504be0b2c01981f709aa019413982a30562126c4d8425f868e05dc33c859f0cbe09ac12f8641071a09942c18c0b1ef60d041f080d90606135c0e483911426179c1ca83fd013e0df40d4829f09160c421beceab05be0df2181c34702ee19e42cf85830682197c1f0826b0c8203646258a1907a20c0640b83f484d70d1c0bb86790b3e160c1a0865f07c219044ea845b082a02520fbc7df05e1076e139817e82ef0ed4135826503b60c0421383a9068e0ed4132826b02ee0c0c03284d901920fcc67a845d03ed109e0b68ad28607376426f430182ee0ed41a0897482ef0ed41a089f51fbe03ec0bb8701068e05dc1a083b513ea28647ef84cd00ca136418084fa82ef05dc551430187e6004c2c683010606109a27dcbcf09eb0a9c67a44cd899a27d21dac341076a1f0c5c684ef81e619042cf858320b9133e2398de0876b2e3426782b90b060d1c1a0832b0f860b2c35180f3076a067c0cc84ef0ac2106404a44ef904241721dac7c301e614b41ba84dd1036416429484730769133e5c6858306821f0c16780f304de15ac2b1905c899b0d040b044978afe167c24b900289872a443b0449d8b02170224bc59f0b02436c2e044838b823de42c08f8088ff062c0c38c2088eb2e6c62b44719516212a224c67901fb05f407e43b599ea313421c8449120e24641da891a88cb04a45b643b58b320ed2229c3a1031a2dda224c95f099a25c2222c8f3029e23ea1c8c38d1ef60e4221ec43f16390f1632f866307c1059e0b389db078910de2e184370b8110ee0bb8b6c884f146c04f891c8847266c28c906e882f167c2d084de88231834179440f82da05ec5c44311805e0c42133c26701ca10ec7e18e4912ed0fd64bf84bf0996243a18ac453065109e613c831487df3edc7ef40998132342a1f1c6ef07610f1e50582b2878b05ac60443c382ee3052141c59905050a7e14f8dc4877f156c5ad43bb82f62e721dcc4171b890ec628e88ec875b12fc3fc89548723103c1c843a182f605dc5b343678a6a36ca13cc27906cd09ee63e8c8d04f62fa214fc29f20d2386a1c6c25f04d615ba1bec4150dfa299420a857303ed0dae23f847482c7047c0b1436784fa2f5a19bc4eb0c4d0cce40f8190862b3c1c5ef43118822119a184c1bd008d0bfe33b8ef883a327940e8899285db132425f89de857f08bc31e8684821f043c17641318c16149409842a98c721664116875c8547132c25f8a2a850b132425f89e884ff0db46d842758bd23b9a139c4cb097e2702129c38504a509660bd816d1705094e0bd816d1709092e0bb817b16e5075e4ea831b16ed071e2c983b30e26368c213866d0aa105365018e38823b1d6475c8499202902fe2cb832f07e2) (q (ReplayFast.packedGroup 6 0xc216426b80061e1a133c00312ed09960018fa084bf000c8014259800616120f8c00303e1095e00187de84a7000c82e424d80060ea2125c00307bd08ee00183fa844f000c8514223800614aa019c0030065087600187008427000c6c3408d800602320fbc0031ea907d6001829c83e7000c3a341ed80063dea0ecc0031f35075e0018fb683ab000c74a41d1800612220dcc0031cb506c60018eaa8353000c69a41a180063b7a0c9c0031895063e0018ed082ef000c601416b800634ea0adc00308e505260018d2e828b000c2b7413d8006179a09cc373008d04ae0018e868253156c2b185ba82470e8c0f6410982921112081c8df0d5a22c207cc0f31cfd039e0a5879a81c7000c31040d98bde1522069c0cf14c60d7443540cf904e0d4441240c780063e7a059c0031dc9028e1aa835b10d500ae093802a81430b0420e40978bbe03e2043c257086100be01a8096805b06c40d7402b83161a0a004c3cf0255001e4ae8a1a8007001c05084f109e600ac00187b90f7e149c3dd4003800e010405080b300060e6401584f309e200b4017841b02120ffc00480cf008605f40dc8001087900be02c80430082004400184f301b2028c264840b149a295c28687ba8057001c01f8009014202cc021804100060e645598b47024e00ac1ff841b021210fa015c007014202cc02c80110006028c530802b08161ea2003c0030732064c003402b814205f40bd8a530002297a003c00700562a3409180e309d205ec52c402b8a4a15742aa80c91e563efc2df40078056000c003866f169e1014274889a800f040c111820109e2028427983e91f0600bc0a080c70f160e1c00480030252034c2748b4d15da2c4452c8df1007204cc0bd8087000d034e2b3855504de2a34004800300521fac44d893902f6039c52c813307a612940694129818e029c79580c88247028421c84f109e627ac29389ec8207028438540e383e6028445040d9814213c427987f10fde149c3f640d3880a111a067c0a10166010c01f85dd0bca13c4279840d13722ac43ff87fb0ffa149c5ae40c78142051205cc3731f5902c64248889065a21d2052c35110f5028600183990326013c064408780060f2c1e98b408103291c16a405584460b4200bc0010096015400b80870102069419140878332021c77440178002015483d859f0c82012c01f8f350376020426a806513163b443038033014a160c7bd85531c4e078c7ae832505be005a040c6410fbe0f44169404b8142012c02a80810002135c26a8065016202e41dc898b202e36244e98cf48173012c02a80010102135405885810c8202e401e893b1c36389c7aa85730216262a05cc0550096020480b90208163167c3208f97147a405c0d040a1809601542cf86410142039451e85811ef63c241d4826681430154320804b18960204000907b0752136c0508665060102866fc8094810300040408ee90cbe199476f8e2f1a16128c02c866a810f190432f86651f6e021a040c59f0c8225d41f782d70cbe0f24241405580aa0004040863f0cf22c9c0b58ad2802f039416882d304c604347848367002e3982047c2631db9020602a804b075200044c58081001e117415384d90b42227451e408188ae136202ac04b0002023c02a819f0132153c04085631802120c0008ee30cf10156025808f0fce000416b83c90c863e6c26e84df082e133c77e8485085e0152047c04b12ea000481d867913f1015638485be809700040dd8001009625bc02a808f09aa01940508ed30c82181c01980b9014b0cd411a40a18a9e13ba047c00112de03cc02a808782c22f0468540558002012c33280fc809740ec224402d8872202c293880c8003021c000804b016210d41a18f2b0bba15942b38f35049a0b2c016808f01a6068c071902305de0b0c1ba8227031d012e04380010aca17942b380b120020294132908d01420d2470d89a9002a069416d8f6b05aa04e4025805506ca41bc1bb40a58002029404340b1810e0004015855d0aaa07da052c5dd0bca17840528e6f0df1021e04382cb005e0002043c08700021774058867301b20bc2059c05f00ba1bc2058c0010bba13cc27b81f509fe0002043c00100060e642b28555010e02c41658413135636a2058c00121ae021a052c16d02f62922043c001010e0b2c0174087800213fc33c83430aba424c04385dd1b82087417940878bba179427882f105e60dd414d8049043a1f8c37884e107d21252025c1a51ec500162cf8436800305dc000863f1b790006094804b0002197c72d4001809605dc0028e1b000204a433c83430c92275416582cf010e353470d89d5010e1f7c3a44087834e1f7c052404b825202c4332865f02ee001470d800113aa00cc0258065034619cc109404b825202c432f800102ee001470d89d50bce00cc16782cb0cca02cc1a186491c3627543ef845b0eae136c215842907be0a24497808704b2012c12980c6816700f429b8348816305dc0028e1b000204a433c83430c92275416584dd0346069c4fb84d8814b0dd430684111ec2137c69b8041052a1a62002c3a9000204a4002834301b219e432f8edf0a6e00fc0e484db102e38dc4824005825205dc1a48673014a019409481770692192400080b1086a13641bd85a108ae400c7bd85bf07e63afc6c98747091a28d4024800508b6283c0ea823b05aa) (ReplayFast.packedGroup 6 0x1f662f817502f2301c5c5825703261c82018c031123602a4334843911fa01f4475859f105e181c7eb8d71091e23bc47a89190af217a40b48d9e815320bc00b80bb02b202a205dc031123620bc00b86750b3e02ec73588f4817720bc00b807d061a013c1a4407d8062246c03e87e5123101f648684c5105d00c6417803100fa02ec1fa407d806220bc03e88f5015223f41978017068e05843c68c5e80fb161c48984390bde20bc47e8fcf11de40fc3c7867f00fa422448c407d8ae20cf4149403191d601f447a80c30872031448c80cb12260344477882f067e17a43218031122a164408b824d12150346475882f0bde2d4c47e40cb91d620bc0628919067e10e42bc80cb11de16641ce40cb8afa23ac41780c512320cfc21c85e90ca60a343be8cff00fa23d410986790ab214bc6cc8914818b10e447588fd0196034406288ee81a317bc41787cf207e1e4c34986d91f9a241a065c07d11ea23f4475882f067217bc4898575018a23bc11682ad207e1bfc3c982f706861b6412840c580fa1ecc47a40c380fa23d417f80a987ea20ba042c44d034101f641783f5061a23ac329863f11fa037c126878d121a0534485407186ca16aa037c047105d01160e88d6c8033050470a8032802b011400a80190b5220ba022c5a9008901a609380d106e21abc20f84d8808b2c1c01dc24d008d00e623482e0805708540ee4019878605b462a817d19360b2c64582cf101205ec5cc801917c60344015831b12e900ae6458133002a276417d86e90d8216a40e54019960e064c3a58e1b032a066c6378247187200ac6514015960e060400a8933126e32c400c819301f205ca00cc181002a24dc6588cad0032099c09680390b5202a40e68b990d86102403440398072005449b8cb1126632b400c818104ce27f40db80a9173239fc6ae80e901e63054037804519660414355806907fe101c6528e9b007501be00a8933126e30e46588e7f01e630540748cad0032099c7c5403b98de080c01d40698e3a111a022c20900770b6463c4039802a32c449b8181126600ec2d480390a4609244fe403b960e008c0c98b988073060400a8c39196224dc499808504ce04b40e686bd0e1a322c6568019006e1b9c63786c1007a27f45838db50d9208042618cb303a60a6c4be81ff0762107c173850b194e075c1db8389004100661ec83cd07a632bc6538ca5085611e46db40159962060400a848701962c1c08c81a8802b32b40c08f630196048409d8015195e04b427583d90072006401d804517c606140c68c5519460b942618e8101e100ee65783d909d6037409d8c8b1ec63054012806900de01c40968b070186031420f842b194e11ec01d807d05ca0a5c17589d9049603dc10a880919661404132853c81ef037460a80251f6a36d41ff8f9702e501f665384c3095d00e60c080cb024201a401f80391946061c0c68c5517c602146298e0d0542008201cc015195e0f6427580dd0302032c090813b1ec630540128069007e04b41728c79098600e43448d8f0daa1aac03e8be3030a315405480f181ba305401281731b6a0924291407d982a04b4078807d010a05cc12a8c5481e3030c0108277039d032e07b8c55030e328c1748b07036100560c08135045232c46518c8b1cde3dac23e8c55002a03a407882e5030a30544c78c7909862f8c01c8267025e032c3b184e0825f10ac6568ca7079a04ba133c0dd195908a609a82db194504d60c38c551cde32c2096cb07026a04cc093812d195e322c61c8c151ec60b8c23b813c8153060458380a903262f8a054c1810152061449b8a6d18a907b6114853a81af046430684ad092500be104802e8147228425f89e4811f16041f985a11bf207b41338f0880ef03940474035814621fc1ad834d112500be03b803501ae008c0178b9084cb377c13242e185c21d6a13ac27509a1088e226822286031354023425184a20b42178c3eb044d07a60f4821a85df000430442ed9a3a33fc16fc33121c50b76689889a817f090426a892709a602fc4fd8a05136e178c45542c995460f5c55a40bf889a02fc30784d5049a19e41648001164e0cbc32d42c99b961e4439a85ef11aa230c4448e5705ba387c46740bf89a613542f48241140a289451f89cb017e2352160c9e1135e06f444b427f8b3a1f5c6a485bc800f215c42f8eed10c212f4433827f054621a44308855097a219c003885b0c7e0d443628729049a217425d844310b20eac795848c856311342ff813c800f001c42e8861097a0904433427f8cee2192003c855054621a41a88861083e12f4433846909b2001c771832b04fd0a8e75b88612042208c42b429d88961fd213fc8551e563b3441d87a31f263b4c349885b10d2218c1f885970aea1a2a120c63f049906ee00b81bb1e4e09047c0898b14521804045824d006619d4007424183763e5c13f8017048228a44c5860104de0c147318459129218cc0f189e68483090400b41bb802e09040dd4295a016011a146c5790c8d0a262fb8d570896359206cc0d9118217cc47342398b0209ac2484171847205c206acbb3030a301a057c0d5084202ba073c5cf10fe039c4ce4217842e0bca0a4c58302910a1e19880ec850b0cac326404b86be08b468240038006012a00bc003002d09f6001836a84e7000c55741e580060792041c0030105022e001808a84df)))) (q (q (ReplayFast.packedGroup 6 0x1742042c0c500e202ac00385a302920fac0bc88c300de22241198f9908961e3c2608d610cfe226c25c8ec9028e233c859832680e3230c444806f00e205e44249033010a235c05f8439017a22e47cc84c10f1e226c764867f016d02f605e812b10e902fe0a684d0810b02ac00380bd10ea08f4424888902f20da46e683290872051c268877d0e6e02fc04288b8817f230c055800702f2130478082f1113502f6444807120662124461806f02f20c341a7815106921d546d2878909a210e40378181061a058446181510ba2318c33a88d68157046c05e8875111201bc1a980bf11ae16640bc84390bd217bc8148849046e160c03886790c86060446184c1113607cc45584df015633a45fd8eb1189a2a6208dc0bd10ea02fc46b859900de22240c0807102f2230c7c2878f098219fc44d85811d92233c6e9832b00c23d6c04e811a817f05e405e8875007a226c26088c2810b181404240bd817a088c4448179066201bc46b85d1118502f64448179017a235c2cc82870bfa15c42bb884905ba233a05ec88902f20cc4186806f030201c402685fb0cea19043ac830503be0c1c132801100660bcc1458a0880df22240378875017e00c405e830111ae230c0bc8a9f05da13043be889b1ba62aaa037c03106e601ba05fc03100de02f405f8438817b01bc0188373017a001c43a818511ae01bc018888906a20db4596824c817b02f421c806f02c600c205ec18511ae21d41ad88c300de00c403881790c1e17a42f780bd089a1fcc30680d7023e1e4442484930e6a1264254861309820414292889b043a157c8434185a12e00c20bdc031037a033a0bcc07111a905d6617889e825b1ae4617847b025a03341c98f38824313a4669404d80b601bc21c88890bd20134424822f1c4a1df468e8d9b11850136444834f1186130414e889b0efa013202dc05b02ea2304442887102f2001c09088a705fa033c0db88b882f305d446988c082eb05d4027805a82eb22f402d817905823b8c0ba83471089016e02d88b882f322dc25d88b882eb22dc44286391dc60cac1a1887106a202ec11785451cee1d4c3c78d0d0626173406f88bb0aea05cc4538597201d05ce2d083f3121210d424841218b3e19cc2bf87e5108a0a140b98c75024105ce44282ad06b222da0b8c3431f71010e769804282db0d0c6bb4169991a199464b415f87e608ea0aec1b7019d05662eb846e829b352c3e440ff90f20d4444640a9948a28bc07f80a882770b64168413589d2337a099c5cd0b8e0cb476d412d86da047c738409b813642fa067c12d006220a4090883902663bbc067863f0062013c06f8835049a20ac73b87911b4e1cd441684431ace0eac2929053106504ce4d680df106217ac7658834825b04b4018412f855a3f8c6a3412180620484096c925106d048601886731b5e20a2001c00302e1046e00182728233000c29b4117800624d2007c003001d04160018a7c81f3000c1cb40f78006118a078c0031d69037e00186928187000c3474075800619aa032c0030c210176001857280b3000c2a9402180060082020c00300e900f60018ee90cea3bfc00b86410cca197c0d08581007a030c71786730b3e037c0f981450652136c1f583f70c22051c0cc81e503f20bd402d82a303de07ec02f805d0be6010402c8882808301942cd80410a22231206fc0030cd60682061c0030cd607cc02384da80cb17cc780873b1b4e1cd4187844300820eac28f85251ace046c061405f8936017646484bd11c9016e45b84bd117d016642188b3115e22b429382748083238425e88c6807b000c0d0859f0c82145c01e8314807f076c528403d88aa004e046815e802300cc16940038082000c2658380801b01940184003800601043f081bd101d000e0098efb002200340ae803d007e0164001867703110166020800d00b1000e02080131df60044006815d007a00fc001872100b325e43e6400d80823bec2bf805b00b200f401f805d00be00340278651000206aa06ac59f0289010e12084dc8083010406a87c71dc61ea43d784bb0f6d01063d380df069603543e38041007a00fc195804301e21e941b8836d0f96001c2cc80f90f7e17bc81f8661016a1e4c3c885d7028e0d1c36d8da703561e846a386ff05ee10443db80691ca21eaa078c36301bd010e06f80130022348c3ce80d50f8e00f401f80f10f7e041407b87a50f3a0cac06f80430f960dd423d87bb0bea164470087ae820b037c06a87c7068a0d843d087a700b200f401f805d000e0b0c15687ac81f3010401f8601060a0bca07bc671031103c601f879d007a1c8406f80f10f9619940c440f181aa1f1c3ce83430f4a0cac06f834b1cee1e3c6868dfb0f5d037e06f80130022059401e803f102e07243ce40df81aa1a5c3e340d58f6e12f43d740d18b2e17f2065c073054e0b0a061c5eb11b502ee37b8793077902761fb809d083102c644988870ba221aa038c0bb0b1601c443a8849045e02c4444824100de0d3c02388b9017636bc461878d0e7e226a038c241008e02ec061807111ad030e05d88071112090446180bb008e194c26e83ed1cea21242bd88b900de0d5c67485f716be0aa41b08860817f02fc06140bb8c7e00ec05d40c386e621d205dc673006202ec46180c32075031609588b88187235c19585d10a0e21d205dcefb02c102a6390825701a9) (q (ReplayFast.packedGroup 6 0x3eb425a845904e21a7c2ac80ab027a342c5e7806d20de030c40a80b68187026433384e0810f03f420a80091022228c12e888080ef01440108643064e3a7c2b68243025205047d6827d01f101463218ee9049a003a010cee905ae0b4c01083231d520c9c080823d00ee014416d818901a5008616b80211c5e342c6848fcb0ac604a404387d901863eb4007402180423914010864305a601b40ad82db05ae3eec03b8269188a307484e80f480430c7c010836305a60b6c03682d7079209a406a40218132137200fc021003e313a084c6750c6103e6085845d01f1041e11286c68203087c74740eb8b321644003812d111903a61a4800881cb05ec06e407d829601f201dc0dd02fe18fc01d40e3889a378c15b830b01c5037606788fb097e00c2009c0f30025036e0828f78807300e402340d7847e07c40fa82a481ab427406740d386c6033a068c17d187502ae2c083e507d21dda047c64101a9010e048804310a63b4c047404380861c1405580df10a102ae0218705074e22744218ec9109e17bc83c884d1b6614942f48dcb0d5a1e444228735089a387a021c0910086013c047c851097a0132021c84f09f202ac421889d1f2640742468399011e20f436880d110a23b8c21a883f14ee0d4429280490882055c02140d19cae20fa047c0ab108622741d2848d203a16841f984f90b02190c0a2808f001a01d4042806b14ee14f428c813c815701342cb884f0bd602444c487911b4e1cd425e88510c7e02ac12688448157110c1878d67075604c4426408f811e4072048c8470b0202ac1f9901d1b0a024446280d7119a0344464804f119617b44438e251b7e1df40038cff1a3a057c16f887281a3211c05583f31b0a23142ba888701a20cac19d8ee3119503461f98d85118a160406888731c76034c1ce88ca81a317ac72b8351119602ec771875302e502ae42388a901ae23342cb80ab11963b8c027804d0656232444385ef1b961e443c78da70e6a343412088b709360d0c06f8873118a08bc1a8813300f20c4c6b388c70bae14943058e2108d902ae42385791152035c4668597110e034419d88730c8602ac1ce88c881573b2415888c5015622da06bc59f110e013476988cb01ae013444388470c8a0cec06d80090cea23242f484d10be6126c3c182750e6a149430b8db305ee23141688527048a40b446340db807a0d2206bc8b720320572069c6430b3216442cb8007118e22a42c08d2c818b0bf406740bf8b2e0ecc14440af8c0202ba05ec1d505a502be3ac80330e2902ae2f681068113194c06940858b6e09aa041c109102501e62f58d068033065c00c40718446011a037c44d01ad00de300868c805320540184025896212cc020400d9c52020a004c071004a37bc0048b270052336400682b303b2059a006c029006e11a404490d9001900de01b802519ae022461e80091836049425081150e5500de012808519ad00a60148089187a002403c8c1a8053009466b8089187a002460d80eb006e00a47b98cd28053022461e8009183603ac35f802519ae022461e846b199a33640c090d90306062c2158c63198e00a46ff402599b202ac0378cd3011230f40048c1b01d6049401280af030243640c58bd91bfe031466380150856040466686ab043208141088c7f05b232da057c089187a00241998c1a8157022461e8009015e306a037c0ab04ee334c0448c3d0012306c0758125164e037405e8c6301b62fb486c806f017e0acc03f80e5033e34240c881650d4a075c169895b0286188c0f08941199903960b0832109b9036e0448c3d0012306c06e80bd18c609dc0758125033a031408080bf0d56062c3708cc705220a6c00a8c7f040a0ad2062c009164e064c15940bf820234e40e140bd830618d2057cc6302ce2252055c0ab19a6002460d8089187a2fb486c806f01ea06f400640ab80e2002460d8089187a02ac05781bd01e902be0448c3d0012306c07586bf006206740b340ab836602560db804c80df022461e8009183603ac092846908f2044c66686b7079a02ba014c9d1053602ac00a4009811230f466c80bf00e201bc014846919a60024664845d19ae37bc32783d9066e00c43e98dd118c603a403f8975033e025478281168013334c0148cd900e2002466b8479199a13a4202838b017900a6090802900df02fc66c8089187a2c9c0c190d903b2318a014c0470061002624c8071017e022461e812707aa00a464d80e5001201bc65b813f018a07b46668def08d60e2c3f4872d18c60ffc5e740c599b6083c062406f817e03945938215041a081c66d8c7318fe098c0e9828f04b20912014c0db0012084408d8cb68013126405f8cd91bde022461e8127006e3d5c39886c307aa00a4004806f199a06041bc90d88237082c062c2cd18e502fe09080b6817b0f4c1cd86910e32111a044c08919b102de07e804c8157081463f4089824201340448b2704ae066455e408982ce0f1c0cc8a6c810b0f64669407181ba334a00fc01f024501be25081c508d20032029c459018d01360bc806f111202ac00388c300e2014c21c804d11ae1f243c78d0d0cfe1dec7e78874809b02ac003807100de060432081f7009a0da47d78db114d202247eb80590cbe0682026c64100a622240bc8875153e093402640538156001c042805311ad0216461888900de05e40428875153e) (ReplayFast.packedGroup 6 0x3bac2dc863f1e5602142d9857f0696013424d903b068600d40038c2f004e233447180bd203a106472e88b507d6071c393830e804f00347698eeb0b7200d40038c2f0c7e3cac042857f009a0d4407f8873017e21bc7e884bb10d9008e46488e708960d540038c2f042639e446f83eb028e1ce46cc400d809a01a4017800d09320a7a006c00d110e009c2348069005e33a426c85a10afe339c01180150b7a00a41364023805e01a467384690046013c05c402385760af4012802708d201340068887119a01a40178ce909ba060479588471192008c7338872805f003401388cd0bee013444384691e56211c0348677119200bc02b80b900d605c40c0802310e5015e7958847110e23340488899054e029c32c87930c72015c00382ad045a166457c84031725015e44388cd0cb21e3c6868f2b0afe211c2d1806b02e22a2c439884b1c72051c0d6402f801a3cac4438027119a19dc464804d093617dc23486590f1e34343c88da7108e01a467184d909ba107c0178c9f055e0ab40038171018221cc5f7832d045e0c4c71c807b02b100be013846900d201340068f2b110e233433b88c90936338c26e81810bee19643c986db108e18fc15580850b722e8c6728cdd07b6008c43981710686342c003822b037e1664141802f0501008e24d85f70cb21e3c68687910e6a369c3c986d9065a08bc0118312804f01a4045400d8afe192c05780770ce6013404c802700d211a4795863f20760cac09a84d909ba16840c080b1054e003480e80570b7202e425d85f3089618ec05188a502ea1b1432c80bb0b221ca43c886d902661cd404b876a80af3cac2bf85bf15163eb4014884b021a0b54281805681631de402640af813201dc013804d0c7601a42348f2b109e0cb4117808b01b2239c2a280bb0cb212ec3a9878f1142343418985cd1b5e037c46c8575015e22c41f890b0815f3cac31f901d0b420fcc11c409980d219dc795863f0fb614cc057407788960134034809900ee21ec33b84a71b9a21e443f85f50d8a1ca408e4077804e013424d85f300ee001c04c8f2b107a01a4769903b10fe0cac36287730dfe1ca40f782f7021e363203bc099009a013c43d85f31da621fc32c879109761cd443680df10ee17ac03b8d66813301a434b402780d2009c34b886a804f013403484bb1102022c44986c50e5217dc0418f2b107e18ec31f830d013219dc32c888f0f26110c1d58ee301be1234195888b004e220c2a2857501d6403a04cc04d097636bc440408b8ce6415a041cf2b107e08bc116886b000e0d0c684406980d218fc329808b009a020c25d88810b123cac71d8ee3065602c4067883f10d603ac2fb86590f1e343411783170c72037c4458575096e410a045c06d009a020c25d8f2b06c60264051822d0115028e021884081330264195903a8133013c0348083009a1b1425d85f70cb21e4c36c806d03021e3c68687910e6a1b6c3948f2b0132028c18985d5012e213c1b680070b32139409740a3809e013425d86391e5621ec43684430756123443783f10b2e037c3af84ed10ed0266026808309763cac04c883d10da15d406f8876813301a402680830d8a013c25d85f70cb21e4c36c806d03021e3c68687910e6a1ca47958313012e028c42780df0aea236204bc49b0045020e443806d110e3cac034804d0bee19643c9804f1192126c04180070f221cd46d386d90302025c1b188730046198204bcf2b108e221c196836310e5020e1b6806a80d301a4466837100d501a602684691e560264041889310a6025c00382ad009e239c24d80b709b213740d281a7018e030c5f08069186d030e02685a11e5618fc153800d0185031e26c804d1e5618fc77580850187407405ec4bb114902de02688931e56214c00382ad016e02b405ccf2b019502de490804c81570d8c03640978132020c1b6836101cd020e04b836506e2020a04cced3009a12ec44988a51dc6026443f831b02da01b204cc04d09762294771832b1e56214c449844b1c7208bc37a8cfd1b4e0fc445a804f091a432c473409786e201b204ac37f0029019632a804c8057019437180bc804f058426f8c6900da020a011c1bf0382175c2e6846f08da185c0158385004e008c127879e805717341638d670c2e044401586b681170db40034087916a238c1d988c080c3181c3ee90210c82063c182875903be018422c821705a901f62558ff880ef149429390b48063182c24d85ef019a169c003859913120a243c883ab1c21004e02680310c7e097c03e801304d101ae0358886808b04b435c847b03fa011404b406d803201ae04a817a80c3180416d82650eca031a02ac01901ba06d44de4051866a03a2020c27904f500a60a1862b1f5900866828dca803306cc0bd40118b6216d40a2400580a2004401085c3151201840a08459008201ac00c8d270009006601085c3151201840a0804100d611741df8ef9003203848258086803300842e180610282190c1df83271a1600640088055017200a202ac3bf064e190c019815b013201b2020c04101ee0152036c5c309c635747418302805300a406880d480c300845448011077e342c2e1864305a61b740a180411f1a0752008c0210b86190c3ac861f0c560042010c6430116008402881411df2190c036815b00122054254810500c101b603b802100a205040838643054e))) (q (q (ReplayFast.packedGroup 6 0x2e001805f00ca013403b80250bd613b403180490be6126c01a806b00a218f430987710ede3584391805707e2112c2218f011b1a43142ec83af02a60554162800b0f7a3ef203bc00300be01940318049003a126c020804b0a5e394a020c5f30a1e009472985250eea1fdc6d185cb20210076001806300920054320805f00ca014402a804d0b3e01dc02b83f10c0e0dc480c804100b6126c096804b061e0074393807f004a071c1d386fc80ef000c03b4063802a0314001818100ed0056026800300be019401785ef00a20d4403580690026005413b903f0f261e4436d873500f211a4306807d0a4a06e42af8b3116c20dd40d28181033e2ad41648ad301de04340df81c100c6009471e83e701b5018e2f586150c260be424f806280fb183401785991ca600942c1827f0096149c5b2824c80f3017c0018065005e17bc00a903f0f221cd43c986db0b3201a4009805106a2016c2c180790a4a394c01285270096182c13f4079893617bc6b386190b9a17ac17b8661004a0cac6fa4015800e000c02f806900260144017835100ca024415c8525002a01e402d860d03722cc41b6807680f3126c73b87910e6a0e1430c4003809a017c001806900f2001c534808680071904043818f0006001c2d6836f1eee160c15c80d700b101e6028808700f2024c19880ed097a15c446240799a2601fa001c06d00a208c40438583066212f403f82fd1152166c0c78d1308a2113c46280030a260fac047405f8c0201e2020c08100f2019c0048013000e01441a6808700aa0ab4020807f1b6616e40b44041800e01e403380090c8201340288041048a04ec16b80330446016c02f8cc5069a0032020c01300f2019c020804d00e701dc0368aa48083001c004859f009a406c1b8901905ea068c02085b700e608d203cc0950cea01f4010806700f20c147368e630112091418c8375006e402c0078b21006501e604a807d00ce19d402880871b72013c017805500960d446b4878f1cc6343471c8089048a0c641b68078811339b4182850508ba023203ec09500a2025c04c804f0cea00bc1a88089060a015c2e880cf201607bc03e85250a621d9c0254099809e19d4026808909563fe42dc8383123d025e0268051012e0cc40064097812a013433a80511db20224255808b019e12f4462809b1d2101f603e8088812b004c071801080a3013454a805080f301e40674087810e01fa039c073054e212c1618a8a812700bc46e804c81232f74009408d8a664262045c5ff023e058c7fc83051aaa104426985391fce0f8a044c01100d100260348008810f013425e8090807f019c0108ab8801b003401f405f801a017a042c00d03b5020e006896a810300341cf407f801a032203dc00d02dd01e60068fd480ef0034480406b801a1f02034c00d0cf1019e006834880cb00344724061801a272a02ec00d1449015e00688ca80ab00344284053801a22fa028c00d10f9013e0068890809700344704049801a22ca022c00d114500d600687c48063003451f402f801a23a2016c00d134900a60068970804b003446d4023801a19e4002401180460c1401482d304b6078c76c8601004a1d6431985391b8e09bc008845100ba3e242334025801a008c0f38601004a00b4312830b02ee0284064402d801a008c182802905a609840f18583005a09bc02c809d019100b62af85be805318042c1810d005200cc258855f0616041433e402980460b3c1828109001d008e00683050c02008c31987590b720b5408680f1005a15ac014402d801a0c1430080230c660b5408680f102161d642dc826f089e000c014d04f013e0322011c30505aa050401184b10209008e18282d50c0200cc2af8137061500860068334803716cc2db808c80330d04002401380a2003600680130042183c01440138032004c006824106110066009818100760064006801300463cac31f8a3b145e386c0d581af00a602b200cc013030200ec00680230afe18fc81d8e3b0032376c0798253189a195200cc29900363cac31f8e1b1f0201fc7ef8975005a03ec0ea8ec10101004e010802f0bde18e4011857f001a3cac00c805501ba06d4498803102c20d0c77190831366004c049857b07da163c2d18a5d0096255a018c00d00320374011863f015100be017800d037a12fc4e1402f801a273412080470031008e010860f002e0032010c04f0872008c01089be8047008c21c402985de41ea013c76300c1008e0de800c804312fc006401d8aea01e415f876e801b00341208efb00b5003600e8eeb001a19dc447400d804e3b4c00e8893110e18ec006834b01063cac41f80df0046222c44184ed0aea0fc42cb8020804f007403240239da600744498887001a01342348f2b0c7e037c77181f311161bf41a1848d0bd602240188d3c803b0074013809500190076026815d0cee19cc00e8027001a239c1aa83510afe001c43d802300ce353c2928102803b15fc339800d009a126c3078027069611a431f80290a4a16c477d803514c6001c06780d7008a40ec01780c1206e16bc7d58d3d1f62012400e8509059e0e3a017c469005e233447188b5010e112c2c98724805f00341a880ff10e602fc4374029804e00341a580290686266c6854029801a009c01a80070b4616fa013c00d1dd63b4c2bf86770b72009c011c8e700460292013c00d1da6) (ReplayFast.packedGroup 4 0x3a001c00300e20032001c439000600c401685ef001a011c0348061049a00d4197805d1662053c1b680b50051000e00180411d21000e0058181008e01a4009803b0c1a093408f844d00062ad4004803900022a8c0378493059612a40828b1680170394262878d13320d744e44007809a01cc01e800b007a015c01e804f002a00bc015800706aa166400c8055009a42b43c986db050207bc1b98363063201a400d84bb09b21004022402b807a005401786431f2a051c1b9812d00a6012c6cc878f00f6358411383eb1e0100560158014803300f400c800a807b005400c8086805700f403f401b80d233a2006c06d0019006611b83410032412c854801b05a63aa411b83411a16190c3a781d4803700641a08237209642a43f38ea8803300641a08ea90c8616cc00d81491b0608dc1a08d0b1d52190c70e802a8053001c0418029008225a2006c0850019010e255808a8073060401c4041897a13140264035805a0d440184027802e4102012c675004d000e0018025067a013401a833b098e2102012c003004a00d60558e2e804b0cec19e8042803b190c6a1807504dd000e19e8002802b000c006c00d0099002e0278003802a000c111805a8007007400180630092005402f806500161494026849b0082012c290858300fe063c0fd809d00b1)) (q (ReplayFast.packedGroup 3 0x19c002804300210016001801b00020062001c00b1cda002400d8069000a33d4001400980160b4c16b82211cda006c034800902ce0f1c00280210792160c0f5869a8017006c005801d0045002e00d800b002a15a400781bb145225d420c400f8036005400b8e63060a009484c808d0026003a012c01b002a005c1858e63060a176c3128a291346117402190510022091200bc01700d22d8200dc02506e2009a00ac015002e006603488150005005630083051cc600cc84c808d002600dc0074013860a00441e08fe713ce402a007c03f048a0a52005c5570ab6160c2c0857d1a8600840dd8d9d001218043178033023e) (ReplayFast.packedGroup 2 0x3800d000a0d8c6bd80030682190c004857d00021804182831903d2086c299816b03a6007a000c0050002006c00581388013006c001800502720004004800b80d22052004c3630682190c3008715006602b2000c363000600041828ef50166066408c40058006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24473 : (runProg 6 (evenMask 217) (s24473,get4 s24473 0) p24473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h16 h46 h47 h64 h78 h90 h91 h96 h104 h106 h109 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s24473 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4621 u109 109) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,(R Z5733 u112 112),Z970,Z970⟩,⟨(R u46 Z1926 46),Z7041,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z207 65),(R (R Z4826 u78 78) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1151,Z6094,Z1151,Z1151⟩,⟨Z2224,(R Z7618 u104 104),Z2224,Z2224⟩,Z3337⟩,⟨⟨(R Z462 u42 42),(R Z4989 u96 96),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 (R u90 Z1422 90) 91),(R Z6470 u104 104),(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,Z2599,Z3619⟩,⟨⟨Z705,(R Z5509 u96 96),Z705,Z705⟩,⟨(R u16 Z1618 16),(R Z6747 u64 64),(R u16 Z1618 16),(R u16 Z1618 16)⟩,(R u120 (R u117 Z2782 117) 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4732,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R (R Z5818 u109 109) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1984,Z7177,Z1984,Z1984⟩,Z3087⟩,⟨⟨(R Z275 u78 78),(R Z4846 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1177,(R Z6166 u64 64),Z1177,Z1177⟩,⟨(R Z2264 u42 42),(R Z7657 u47 47),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3388⟩,⟨⟨Z541,Z5050,Z541,Z541⟩,⟨(R Z1495 u89 89),(R Z6560 u47 47),(R Z1495 u89 89),(R Z1495 u89 89)⟩,Z2661,Z3696⟩,⟨⟨Z748,(R Z5567 u112 112),Z748,Z748⟩,⟨Z1744,(R Z6847 u64 64),Z1744,Z1744⟩,(R u120 (R u117 Z2835 117) 120),(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4756 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),Z5866,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2053 u56 56),Z7260,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z327,(R Z4875 u78 78),Z327,Z327⟩,⟨(R u120 Z1224 120),Z6256,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u46 Z2356 46),(R (R Z7731 u47 47) u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3471⟩,⟨⟨(R u68 Z587 68),(R Z5172 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u90 Z1531 90),(R Z6630 u104 104),(R u90 Z1531 90),(R u90 Z1531 90)⟩,(R u53 Z2724 53),Z3741⟩,⟨⟨(R u16 Z778 16),(R (R Z5630 u96 96) u109 109),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1814,Z6912,Z1814,Z1814⟩,(R u120 (R Z2909 u104 104) 120),(R Z4041 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4777 u78 78) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1113,Z6022,Z1113,Z1113⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z7360,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3244⟩,⟨⟨(R u68 Z361 68),(R Z4896 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1376 91),(R Z6378 u104 104),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2452 u112 112),(R (R Z7786 u64 64) u104 104),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3548⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z5261 u112 112),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u91 Z1590 91),(R (R Z6708 u47 47) u64 64),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u117 Z2744 117),Z3806⟩,⟨⟨(R Z888 u26 26),(R Z5673 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u68 Z1853 68),Z6977,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2939 121),(R Z4464 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4644 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),Z5745,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u46 Z1939 46),(R Z7067 u64 64),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4831 u78 78) u96 96) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1158,Z6106,Z1158,Z1158⟩,⟨Z2230,(R Z7640 u47 47),Z2230,Z2230⟩,Z3352⟩,⟨⟨(R u106 Z470 106),Z5000,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1430 91),Z6494,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2611 u122 122),Z3637⟩,⟨⟨(R u16 Z710 16),(R Z5516 u96 96),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1659,Z6774,Z1659,Z1659⟩,(R u117 Z2787 117),Z3879⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4739 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5826 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2018,(R Z7185 u47 47),Z2018,Z2018⟩,Z3097⟩,⟨⟨Z281,(R (R Z4851 u78 78) u109 109),Z281,Z281⟩,⟨Z1181,Z6202,Z1181,Z1181⟩,⟨(R u106 Z2270 106),(R Z7673 u104 104),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3415⟩,⟨⟨(R u4 Z554 4),(R Z5108 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1499 u89 89),Z6570,(R Z1499 u89 89),(R Z1499 u89 89)⟩,Z2675,Z3722⟩,⟨⟨(R Z752 u80 80),Z5575,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1761,(R (R Z6871 u47 47) u104 104),Z1761,Z1761⟩,(R u117 Z2845 117),(R Z4004 u78 78)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4761 u78 78) u112 112),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1077,Z5966,Z1077,Z1077⟩,⟨Z2083,Z7310,Z2083,Z2083⟩,Z3199⟩,⟨⟨Z332,(R (R Z4880 u78 78) u109 109),Z332,Z332⟩,⟨(R u90 Z1325 90),(R Z6270 u104 104),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u46 Z2363 46),(R Z7747 u64 64),(R u46 Z2363 46),(R u46 Z2363 46)⟩,Z3489⟩,⟨⟨Z602,Z5181,Z602,Z602⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6652 u64 64),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u53 Z2729 53),Z3756⟩,⟨⟨(R u16 Z782 16),(R (R Z5635 u96 96) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1818,Z6920,Z1818,Z1818⟩,(R u57 Z2916 57),(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4783 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1119,Z6034,Z1119,Z1119⟩,⟨Z2189,(R Z7367 u47 47),Z2189,Z2189⟩,Z3258⟩,⟨⟨Z387,(R Z4903 u78 78),Z387,Z387⟩,⟨(R u91 Z1386 91),Z6418,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u46 (R u16 Z2469 16) 46),(R (R Z7795 u47 47) u64 64),(R u46 (R u16 Z2469 16) 46),(R u46 (R u16 Z2469 16) 46)⟩,Z3583⟩,⟨⟨(R u16 Z654 16),(R (R Z5285 u109 109) u112 112),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1594,Z6719,Z1594,Z1594⟩,(R u117 Z2749 117),Z3835⟩,⟨⟨(R u90 Z905 90),(R Z5686 u109 109),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u68 Z1864 68),Z6992,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2947 57),(R Z4486 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4670 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R Z5797 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1969,Z7108,Z1969,Z1969⟩,Z3072⟩,⟨⟨Z228,(R (R Z4836 u78 78) u96 96),Z228,Z228⟩,⟨Z1163,Z6126,Z1163,Z1163⟩,⟨Z2236,Z7645,Z2236,Z2236⟩,Z3359⟩,⟨⟨(R Z514 u27 27),(R Z5035 u109 109),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1464,(R Z6510 u104 104),Z1464,Z1464⟩,Z2635,Z3647⟩,⟨⟨Z717,(R Z5525 u112 112),Z717,Z717⟩,⟨(R u65 Z1692 65),Z6819,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2817 53),Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4745 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5841 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2025 u104 104),Z7227,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R Z3101 u122 122)⟩,⟨⟨Z304,(R Z4856 u78 78),Z304,Z304⟩,⟨(R Z1205 u56 56),(R Z6222 u47 47),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 Z2282 106),(R (R Z7686 u47 47) u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3422⟩,⟨⟨(R u4 Z561 4),(R (R Z5120 u96 96) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1504,(R Z6600 u64 64),Z1504,Z1504⟩,(R u120 Z2697 120),Z3729⟩,⟨⟨(R Z756 u80 80),(R (R Z5590 u96 96) u109 109),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1779,Z6896,Z1779,Z1779⟩,(R u120 Z2890 120),(R (R Z4021 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4766 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1098,Z5986,Z1098,Z1098⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7334,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z4884 u78 78) u112 112),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),Z6286,(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,⟨(R u46 (R Z2374 u42 42) 46),(R (R Z7756 u47 47) u104 104),(R u46 (R Z2374 u42 42) 46),(R u46 (R Z2374 u42 42) 46)⟩,Z3500⟩,⟨⟨Z615,(R Z5235 u96 96),Z615,Z615⟩,⟨Z1557,(R (R Z6670 u64 64) u104 104),Z1557,Z1557⟩,(R u53 Z2736 53),Z3778⟩,⟨⟨(R u1 Z814 1),(R Z5642 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),(R Z6929 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2921 57),Z4186⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4817 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1126,Z6054,Z1126,Z1126⟩,⟨(R Z2215 u47 47),(R Z7528 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3291⟩,⟨⟨(R u65 Z415 65),Z4936,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 (R Z1390 u89 89) 91),Z6442,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7834 u47 47) u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3589⟩,⟨⟨(R u46 Z662 46),(R Z5296 u112 112),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R u91 Z1598 91),Z6736,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u53 Z2758 53),Z3859⟩,⟨⟨(R Z938 u27 27),(R Z5691 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1885 53),(R Z7008 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z3001 57),Z4504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4688,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),Z5809,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7134 u47 47),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R Z3077 u64 64)⟩,⟨⟨Z257,(R (R Z4841 u78 78) u109 109),Z257,Z257⟩,⟨Z1169,Z6142,Z1169,Z1169⟩,⟨Z2242,Z7650,Z2242,Z2242⟩,Z3382⟩,⟨⟨(R u91 Z529 91),(R Z5040 u112 112),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1475,Z6534,Z1475,Z1475⟩,Z2647,Z3690⟩,⟨⟨Z744,(R (R Z5559 u109 109) u112 112),Z744,Z744⟩,⟨Z1712,(R Z6828 u64 64),Z1712,Z1712⟩,(R u53 Z2821 53),Z3950⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4750 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5846 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2029,(R Z7237 u64 64),Z2029,Z2029⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z315,(R (R Z4869 u78 78) u112 112),Z315,Z315⟩,⟨(R u120 Z1212 120),Z6242,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2321 u47 47),(R Z7699 u104 104),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3428⟩,⟨⟨(R u68 Z574 68),(R Z5131 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1514,(R Z6618 u47 47),Z1514,Z1514⟩,(R u120 Z2709 120),Z3735⟩,⟨⟨(R u16 Z771 16),(R Z5605 u96 96),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1796,Z6905,Z1796,Z1796⟩,(R u120 Z2903 120),(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4772 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1105,(R Z6006 u104 104),Z1105,Z1105⟩,⟨(R u106 Z2166 106),Z7354,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u4 Z347 4),(R Z4891 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1372 91),Z6358,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2448 u109 109) u112 112),(R (R Z7767 u47 47) u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3531⟩,⟨⟨Z637,(R Z5244 u96 96),Z637,Z637⟩,⟨Z1567,(R Z6686 u64 64),Z1567,Z1567⟩,(R u117 Z2740 117),Z3789⟩,⟨⟨(R Z859 u89 89),(R Z5651 u96 96),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u4 Z1836 4),(R Z6965 u104 104),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2929 57),Z4400⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4821 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1134,Z6074,Z1134,Z1134⟩,⟨Z2220,(R Z7577 u64 64),Z2220,Z2220⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u65 Z428 65),(R Z4982 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1412,Z6457,Z1412,Z1412⟩,⟨Z2560,(R (R Z7847 u47 47) u64 64),Z2560,Z2560⟩,Z3595⟩,⟨⟨(R u16 Z666 16),Z5306,(R u16 Z666 16),(R u16 Z666 16)⟩,⟨(R u16 Z1609 16),Z6741,(R u16 Z1609 16),(R u16 Z1609 16)⟩,(R u53 Z2762 53),Z3866⟩,⟨⟨(R u91 Z954 91),Z5707,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1909 117),(R Z7030 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z3013 57),(R Z4596 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4623 u109 109) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),(R Z5735 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u46 Z1933 46),Z7055,(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z208 65),(R (R Z4827 u78 78) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1153,(R Z6098 u64 64),Z1153,Z1153⟩,⟨Z2225,Z7633,Z2225,Z2225⟩,Z3339⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4990 u96 96),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R u91 (R u90 Z1423 90) 91),Z6474,(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,Z2602,Z3620⟩,⟨⟨(R u16 Z706 16),(R (R Z5513 u96 96) u109 109),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u16 Z1620 16),Z6767,(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R u120 (R u117 Z2783 117) 120),Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4734 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5820 u109 109) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1990,Z7179,Z1990,Z1990⟩,Z3088⟩,⟨⟨(R Z276 u78 78),(R Z4847 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1178,(R Z6168 u64 64),Z1178,Z1178⟩,⟨(R Z2266 u42 42),(R Z7659 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3390⟩,⟨⟨Z546,Z5055,Z546,Z546⟩,⟨(R Z1496 u89 89),Z6562,(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2665,Z3716⟩,⟨⟨Z749,(R Z5569 u112 112),Z749,Z749⟩,⟨(R u106 Z1746 106),Z6851,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u120 (R u117 Z2836 117) 120),(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4757 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),Z5868,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2054 u56 56),(R Z7264 u64 64),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z328,(R (R (R Z4876 u78 78) u109 109) u112 112),Z328,Z328⟩,⟨(R Z1229 u96 96),Z6258,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u46 Z2357 46),Z7734,(R u46 Z2357 46),(R u46 Z2357 46)⟩,Z3472⟩,⟨⟨(R u68 Z592 68),(R Z5175 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u90 Z1533 90),Z6634,(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u53 Z2725 53),Z3743⟩,⟨⟨(R u16 Z779 16),(R (R Z5631 u96 96) u109 109),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1815,(R Z6914 u47 47),Z1815,Z1815⟩,(R u120 (R Z2910 u104 104) 120),(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4778 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1114,(R Z6026 u64 64),Z1114,Z1114⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z7361 u64 64),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3245⟩,⟨⟨(R u68 Z366 68),(R Z4897 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1377 91),Z6394,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2453 u109 109),(R Z7788 u47 47),(R Z2453 u109 109),(R Z2453 u109 109)⟩,Z3550⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z5266,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u91 Z1591 91),(R Z6710 u64 64),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u117 Z2745 117),Z3808⟩,⟨⟨(R u90 Z895 90),(R (R Z5680 u109 109) u112 112),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u68 Z1854 68),(R Z6981 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2940 121),(R Z4466 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4652 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),Z5750,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u46 Z1942 46),(R Z7101 u104 104),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z218 65),(R (R Z4832 u78 78) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1160,Z6114,Z1160,Z1160⟩,⟨Z2232,(R Z7642 u64 64),Z2232,Z2232⟩,Z3353⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z5022 u112 112),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u90 Z1436 90),Z6498,(R u90 Z1436 90),(R u90 Z1436 90)⟩,Z2613,Z3641⟩,⟨⟨(R u16 Z711 16),(R Z5518 u96 96),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u1 Z1663 1),(R Z6776 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2788 117),Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4742 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R Z5835 u109 109),Z1023,Z1023⟩,⟨Z2021,(R Z7187 u64 64),Z2021,Z2021⟩,Z3098⟩,⟨⟨Z301,(R (R Z4852 u78 78) u112 112),Z301,Z301⟩,⟨Z1182,Z6206,Z1182,Z1182⟩,⟨(R u106 Z2271 106),(R (R Z7675 u47 47) u104 104),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3417⟩,⟨⟨(R u4 Z555 4),Z5109,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1500,Z6574,Z1500,Z1500⟩,Z2681,Z3725⟩,⟨⟨(R Z753 u80 80),Z5585,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1765,(R (R Z6873 u64 64) u104 104),Z1765,Z1765⟩,(R u117 Z2846 117),(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4762 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,Z5974,Z1088,Z1088⟩,⟨(R u57 Z2095 57),(R Z7326 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z333,(R (R Z4881 u78 78) u109 109),Z333,Z333⟩,⟨(R u90 Z1326 90),Z6274,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u46 Z2364 46),(R Z7751 u47 47),(R u46 Z2364 46),(R u46 Z2364 46)⟩,Z3493⟩,⟨⟨Z603,Z5192,Z603,Z603⟩,⟨Z1553,(R Z6654 u104 104),Z1553,Z1553⟩,(R u53 Z2731 53),Z3763⟩,⟨⟨(R u16 Z783 16),(R (R Z5636 u96 96) u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u4 Z1822 4),Z6922,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2917 57),(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4813 u78 78) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1122,Z6038,Z1122,Z1122⟩,⟨Z2198,Z7502,Z2198,Z2198⟩,Z3259⟩,⟨⟨(R u1 Z389 1),(R Z4914 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1387 91),Z6422,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u16 Z2472 16),(R (R Z7805 u47 47) u104 104),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3585⟩,⟨⟨(R u16 Z655 16),(R Z5290 u109 109),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨Z1595,(R Z6725 u104 104),Z1595,Z1595⟩,(R u117 Z2750 117),Z3837⟩,⟨⟨(R u90 Z908 90),(R Z5687 u112 112),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1871,(R Z6998 u47 47),Z1871,Z1871⟩,(R u57 Z2948 57),(R Z4487 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4672 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R Z5799 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1971 u104 104) u110 110),Z7109,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R Z3073 u64 64)⟩,⟨⟨Z248,(R (R Z4837 u78 78) u96 96),Z248,Z248⟩,⟨Z1165,Z6130,Z1165,Z1165⟩,⟨Z2238,(R Z7646 u104 104),Z2238,Z2238⟩,Z3373⟩,⟨⟨Z515,(R Z5036 u112 112),Z515,Z515⟩,⟨Z1469,Z6514,Z1469,Z1469⟩,Z2637,Z3684⟩,⟨⟨Z722,Z5529,Z722,Z722⟩,⟨(R u65 Z1700 65),Z6820,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2818 53),Z3884⟩⟩,⟨⟨⟨Z88,(R Z4746 u78 78),Z88,Z88⟩,⟨(R u117 Z1053 117),(R Z5842 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2026 u104 104),Z7228,(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R Z3102 u122 122)⟩,⟨⟨Z306,(R Z4857 u78 78),Z306,Z306⟩,⟨(R Z1206 u56 56),Z6226,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u106 Z2284 106),(R Z7687 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3424⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z5121 u96 96),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1508,Z6602,Z1508,Z1508⟩,(R u120 Z2703 120),Z3730⟩,⟨⟨(R u16 Z761 16),(R (R Z5591 u96 96) u112 112),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1782,(R Z6898 u47 47),Z1782,Z1782⟩,(R u120 Z2894 120),(R (R Z4022 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4767 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1100,Z5990,Z1100,Z1100⟩,⟨(R u121 Z2123 121),(R Z7337 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3211⟩,⟨⟨(R u4 Z340 4),(R (R Z4886 u78 78) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u122 122),(R Z6292 u64 64),(R (R u90 (R Z1337 u89 89) 90) u122 122),(R (R u90 (R Z1337 u89 89) 90) u122 122)⟩,⟨Z2445,(R (R Z7758 u64 64) u104 104),Z2445,Z2445⟩,Z3501⟩,⟨⟨Z618,(R Z5236 u96 96),Z618,Z618⟩,⟨Z1561,(R (R Z6672 u64 64) u104 104),Z1561,Z1561⟩,(R u117 Z2737 117),Z3780⟩,⟨⟨(R u65 Z840 65),(R Z5644 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),(R Z6931 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2922 57),Z4243⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4818 u78 78) u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1127,Z6058,Z1127,Z1127⟩,⟨Z2216,(R Z7530 u64 64),Z2216,Z2216⟩,(R u120 Z3292 120)⟩,⟨⟨(R u65 Z418 65),(R Z4966 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 (R Z1391 u89 89) 91),Z6450,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7835 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3591⟩,⟨⟨(R u16 Z663 16),(R Z5297 u112 112),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1599,Z6737,Z1599,Z1599⟩,(R u53 Z2759 53),Z3860⟩,⟨⟨(R Z941 u27 27),(R Z5692 u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1900 117),Z7017,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z3002 57),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),Z5814,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1975 u110 110),(R Z7136 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R Z3078 u64 64)⟩,⟨⟨Z258,(R (R Z4842 u78 78) u112 112),Z258,Z258⟩,⟨Z1172,(R Z6146 u104 104),Z1172,Z1172⟩,⟨Z2248,(R Z7651 u64 64),Z2248,Z2248⟩,Z3384⟩,⟨⟨(R u91 Z531 91),(R Z5041 u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1476,Z6538,Z1476,Z1476⟩,Z2648,Z3691⟩,⟨⟨Z745,(R Z5564 u109 109),Z745,Z745⟩,⟨(R Z1734 u42 42),Z6830,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2822 53),Z3954⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4751 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5850 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2032,(R Z7254 u47 47),Z2032,Z2032⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z316,(R Z4870 u78 78),Z316,Z316⟩,⟨(R u120 Z1215 120),Z6246,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u46 Z2350 46),Z7700,(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3446⟩,⟨⟨(R u68 Z580 68),Z5137,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1515,Z6622,Z1515,Z1515⟩,(R u120 Z2710 120),Z3737⟩,⟨⟨(R u16 Z772 16),(R (R Z5618 u96 96) u112 112),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1803,Z6908,Z1803,Z1803⟩,(R u120 (R Z2906 u104 104) 120),(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4773 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1107,Z6010,Z1107,Z1107⟩,⟨(R u106 Z2171 106),Z7355,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z4892 u78 78),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u91 Z1373 91),Z6362,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z7768 u64 64),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3540⟩,⟨⟨Z639,(R Z5245 u96 96),Z639,Z639⟩,⟨Z1568,(R Z6688 u64 64),Z1568,Z1568⟩,(R u117 Z2741 117),Z3799⟩,⟨⟨Z864,(R Z5652 u96 96),Z864,Z864⟩,⟨(R u4 Z1837 4),Z6966,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 Z2935 121),(R Z4446 u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4823 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1135,(R Z6078 u104 104),Z1135,Z1135⟩,⟨Z2221,(R Z7587 u64 64),Z2221,Z2221⟩,Z3319⟩,⟨⟨(R u65 Z431 65),(R (R Z4983 u96 96) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1415 u26 26) u27 27),Z6458,(R (R Z1415 u26 26) u27 27),(R (R Z1415 u26 26) u27 27)⟩,Z2576,Z3596⟩,⟨⟨(R u46 (R u16 Z667 16) 46),Z5310,(R u46 (R u16 Z667 16) 46),(R u46 (R u16 Z667 16) 46)⟩,⟨Z1611,(R Z6742 u104 104),Z1611,Z1611⟩,(R u53 Z2763 53),Z3868⟩,⟨⟨(R u91 Z958 91),(R (R Z5725 u109 109) u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1913 117),(R (R Z7035 u47 47) u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z3026 121),Z4600⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4624 u109 109) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R Z5736 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u46 Z1935 46),Z7058,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z212 65),(R (R Z4829 u78 78) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1155,(R Z6100 u64 64),Z1155,Z1155⟩,⟨Z2226,(R Z7637 u104 104),Z2226,Z2226⟩,Z3341⟩,⟨⟨(R (R Z465 u26 26) u42 42),(R Z4994 u109 109),(R (R Z465 u26 26) u42 42),(R (R Z465 u26 26) u42 42)⟩,⟨(R u91 (R u90 Z1424 90) 91),Z6486,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,(R Z2607 u122 122),Z3633⟩,⟨⟨(R u16 Z707 16),(R (R Z5514 u96 96) u112 112),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u16 Z1623 16),Z6768,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u117 Z2785 117),Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4737 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5821 u109 109) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1998 u47 47),(R Z7182 u104 104),(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z3095⟩,⟨⟨(R Z279 u78 78),(R Z4848 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1179,Z6170,Z1179,Z1179⟩,⟨Z2267,(R Z7666 u64 64),Z2267,Z2267⟩,Z3412⟩,⟨⟨(R u4 Z548 4),Z5056,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1497,(R Z6566 u64 64),Z1497,Z1497⟩,Z2666,Z3719⟩,⟨⟨Z750,(R Z5570 u112 112),Z750,Z750⟩,⟨(R u106 Z1749 106),(R Z6860 u47 47),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u117 Z2843 117),(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4759 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1070,Z5958,Z1070,Z1070⟩,⟨(R Z2055 u56 56),(R (R Z7291 u47 47) u64 64),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3158⟩,⟨⟨Z329,(R (R Z4877 u78 78) u109 109),Z329,Z329⟩,⟨(R u57 Z1253 57),Z6262,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u46 Z2358 46),Z7736,(R u46 Z2358 46),(R u46 Z2358 46)⟩,Z3475⟩,⟨⟨(R Z595 u80 80),(R Z5176 u112 112),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1535,(R Z6642 u47 47),Z1535,Z1535⟩,(R u53 Z2726 53),Z3745⟩,⟨⟨(R u16 Z780 16),(R (R Z5632 u96 96) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1816,Z6915,Z1816,Z1816⟩,(R u120 (R Z2911 u104 104) 120),(R Z4043 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4781 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1116,(R Z6028 u64 64),Z1116,Z1116⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7364 u104 104),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3247⟩,⟨⟨(R u68 Z372 68),(R Z4901 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1384 91),Z6402,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 Z2465 46),Z7789,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3581⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5278 u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u91 Z1592 91),(R Z6712 u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u117 Z2747 117),Z3823⟩,⟨⟨(R u90 Z899 90),(R Z5684 u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u68 Z1859 68),(R Z6986 u104 104),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2942 121),(R Z4468 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4656 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R (R Z5789 u109 109) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u46 Z1944 46),Z7102,(R u46 Z1944 46),(R u46 Z1944 46)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z219 65),(R (R Z4833 u78 78) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1161,Z6118,Z1161,Z1161⟩,⟨Z2233,Z7643,Z2233,Z2233⟩,Z3355⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R (R Z5029 u109 109) u112 112),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨Z1447,Z6502,Z1447,Z1447⟩,Z2623,Z3642⟩,⟨⟨(R u16 Z713 16),(R Z5519 u96 96),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u1 Z1672 1),(R Z6778 u64 64),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u117 Z2789 117),Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4743 u78 78) u109 109),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5837 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2023,Z7220,Z2023,Z2023⟩,(R Z3099 u122 122)⟩,⟨⟨Z302,(R Z4853 u78 78),Z302,Z302⟩,⟨Z1184,(R Z6210 u104 104),Z1184,Z1184⟩,⟨(R u106 Z2272 106),(R (R Z7677 u64 64) u104 104),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3418⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z5113,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1502,(R Z6592 u47 47),Z1502,Z1502⟩,(R Z2691 u56 56),Z3726⟩,⟨⟨(R Z754 u80 80),Z5586,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1773,(R (R Z6882 u47 47) u64 64),Z1773,Z1773⟩,(R u117 Z2847 117),(R (R Z4018 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4763 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1093,Z5978,Z1093,Z1093⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7327,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R Z3206 u122 122)⟩,⟨⟨Z334,(R (R Z4882 u78 78) u109 109),Z334,Z334⟩,⟨(R u90 Z1328 90),(R Z6282 u47 47),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u46 Z2368 46),(R Z7753 u64 64),(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3495⟩,⟨⟨Z607,(R Z5227 u109 109),Z607,Z607⟩,⟨Z1555,(R (R Z6662 u47 47) u104 104),Z1555,Z1555⟩,(R u53 Z2732 53),Z3775⟩,⟨⟨(R u16 Z784 16),(R (R Z5637 u96 96) u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u4 Z1825 4),Z6923,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2918 57),(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4814 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1124,Z6046,Z1124,Z1124⟩,⟨(R Z2210 u47 47),(R Z7506 u104 104),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3260⟩,⟨⟨(R u1 Z392 1),Z4920,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z6426 u104 104),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7807 u64 64) u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3586⟩,⟨⟨(R u46 (R u16 Z656 16) 46),(R Z5291 u109 109),(R u46 (R u16 Z656 16) 46),(R u46 (R u16 Z656 16) 46)⟩,⟨(R u91 Z1596 91),Z6731,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u117 Z2751 117),Z3854⟩,⟨⟨Z913,(R Z5688 u112 112),Z913,Z913⟩,⟨(R u53 Z1879 53),(R Z7000 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2951 57),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4676,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R Z5800 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7117 u64 64),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R Z3074 u64 64)⟩,⟨⟨Z249,(R Z4838 u78 78),Z249,Z249⟩,⟨Z1166,Z6134,Z1166,Z1166⟩,⟨Z2239,Z7647,Z2239,Z2239⟩,Z3375⟩,⟨⟨(R Z517 u27 27),(R Z5037 u112 112),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1470,Z6526,Z1470,Z1470⟩,Z2639,Z3686⟩,⟨⟨Z742,(R Z5535 u112 112),Z742,Z742⟩,⟨(R u65 Z1703 65),(R Z6823 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2819 53),Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4748 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5844 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2027 u104 104),Z7229,(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3105⟩,⟨⟨Z309,(R Z4858 u78 78),Z309,Z309⟩,⟨(R Z1207 u56 56),(R Z6232 u64 64),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2293 u112 112),(R Z7694 u47 47),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3425⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z5125 u96 96),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1509,(R Z6606 u104 104),Z1509,Z1509⟩,(R u120 Z2704 120),Z3732⟩,⟨⟨(R u16 Z762 16),(R Z5597 u96 96),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1787,Z6901,Z1787,Z1787⟩,(R u120 Z2896 120),(R (R Z4023 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4770 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1102,Z5998,Z1102,Z1102⟩,⟨(R u121 Z2125 121),(R Z7342 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u4 Z341 4),(R (R Z4887 u78 78) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z6350,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2446,(R Z7760 u47 47),Z2446,Z2446⟩,Z3505⟩,⟨⟨Z619,(R (R Z5239 u96 96) u109 109),Z619,Z619⟩,⟨Z1562,(R Z6678 u47 47),Z1562,Z1562⟩,(R u117 Z2738 117),Z3784⟩,⟨⟨(R u65 Z843 65),(R Z5645 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1833 4),Z6946,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2927 57),(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4819 u78 78) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1128,Z6062,Z1128,Z1128⟩,⟨Z2217,Z7568,Z2217,Z2217⟩,(R u120 Z3295 120)⟩,⟨⟨(R u65 Z422 65),(R Z4972 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z6454,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7836 u64 64) u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3593⟩,⟨⟨(R u16 Z664 16),Z5302,(R u16 Z664 16),(R u16 Z664 16)⟩,⟨(R Z1603 u96 96),Z6738,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u53 Z2760 53),Z3861⟩,⟨⟨(R u91 Z948 91),Z5701,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1903 117),(R Z7021 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z3010 57),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4692,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z5816,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z7171 u47 47) u64 64),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3084⟩,⟨⟨Z264,(R Z4843 u78 78),Z264,Z264⟩,⟨Z1174,(R Z6158 u47 47),Z1174,Z1174⟩,⟨Z2250,(R Z7654 u104 104),Z2250,Z2250⟩,Z3385⟩,⟨⟨(R u91 Z535 91),Z5046,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1481,Z6542,Z1481,Z1481⟩,Z2649,Z3692⟩,⟨⟨Z746,(R Z5565 u109 109),Z746,Z746⟩,⟨Z1735,Z6834,Z1735,Z1735⟩,(R u120 (R u117 Z2833 117) 120),(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4754 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5851 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2051 u56 56),(R Z7256 u64 64),(R Z2051 u56 56),(R Z2051 u56 56)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z322,(R Z4873 u78 78),Z322,Z322⟩,⟨(R u120 Z1218 120),Z6250,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u46 Z2351 46),(R Z7702 u47 47),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3469⟩,⟨⟨(R u68 Z581 68),(R Z5158 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1516,(R Z6626 u64 64),Z1516,Z1516⟩,Z2716,Z3738⟩,⟨⟨(R u16 Z774 16),(R (R (R Z5625 u96 96) u109 109) u112 112),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1808,Z6910,Z1808,Z1808⟩,(R u120 Z2907 120),(R Z4039 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4775 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1108,(R Z6017 u47 47),Z1108,Z1108⟩,⟨(R u106 Z2177 106),(R Z7356 u104 104),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4893 u78 78),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u91 Z1374 91),Z6370,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z7782 u104 104),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3545⟩,⟨⟨(R Z646 u78 78),(R Z5250 u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1569,(R Z6702 u47 47),Z1569,Z1569⟩,(R u117 Z2742 117),Z3801⟩,⟨⟨(R Z885 u26 26),(R Z5656 u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u4 Z1838 4),(R Z6970 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 Z2936 121),(R Z4448 u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4824 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,Z6082,Z1137,Z1137⟩,⟨Z2222,Z7588,Z2222,Z2222⟩,Z3323⟩,⟨⟨(R Z436 u89 89),(R (R Z4984 u96 96) u112 112),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1418 u26 26) u27 27),Z6462,(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,Z2581,Z3613⟩,⟨⟨(R u46 (R u16 Z668 16) 46),Z5311,(R u46 (R u16 Z668 16) 46),(R u46 (R u16 Z668 16) 46)⟩,⟨(R u16 Z1612 16),(R Z6745 u47 47),(R u16 Z1612 16),(R u16 Z1612 16)⟩,(R u120 (R u117 Z2780 117) 120),Z3873⟩,⟨⟨(R u91 Z961 91),(R Z5730 u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1919 u109 109),(R Z7036 u64 64),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u121 Z3027 121),Z4604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4639 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),(R Z5737 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,(R Z7065 u47 47),Z1937,Z1937⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4830 u78 78) u96 96) u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1157,Z6102,Z1157,Z1157⟩,⟨Z2228,Z7638,Z2228,Z2228⟩,Z3351⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R Z4995 u112 112),(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R u91 Z1429 91),(R Z6492 u64 64),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2608 u122 122),Z3635⟩,⟨⟨(R u16 Z708 16),(R Z5515 u96 96),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R Z1628 u64 64),Z6769,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u117 Z2786 117),Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4738 u78 78) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5822 u109 109) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2003 u47 47),Z7183,(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z3096⟩,⟨⟨(R Z280 u78 78),(R Z4850 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1180,Z6178,Z1180,Z1180⟩,⟨(R Z2268 u42 42),(R Z7672 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3413⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z5102 u96 96),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R Z1498 u89 89),(R Z6568 u64 64),(R Z1498 u89 89),(R Z1498 u89 89)⟩,Z2668,Z3721⟩,⟨⟨Z751,(R Z5571 u112 112),Z751,Z751⟩,⟨(R u106 Z1755 106),(R Z6862 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u117 Z2844 117),(R (R Z4000 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4760 u78 78) u109 109),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1076,Z5962,Z1076,Z1076⟩,⟨(R Z2056 u56 56),Z7307,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R Z3180 u64 64)⟩,⟨⟨Z330,(R (R Z4878 u78 78) u109 109),Z330,Z330⟩,⟨(R u57 Z1254 57),Z6266,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u46 Z2362 46),(R Z7740 u64 64),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3488⟩,⟨⟨Z599,(R Z5177 u112 112),Z599,Z599⟩,⟨(R u90 Z1544 90),Z6646,(R u90 Z1544 90),(R u90 Z1544 90)⟩,(R u53 Z2728 53),Z3746⟩,⟨⟨(R u16 Z781 16),(R (R Z5633 u96 96) u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1817,(R Z6916 u64 64),Z1817,Z1817⟩,(R u57 Z2914 57),(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4782 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1118,Z6030,Z1118,Z1118⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z7365,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3256⟩,⟨⟨(R (R Z384 u80 80) u104 104),(R Z4902 u78 78),(R (R Z384 u80 80) u104 104),(R (R Z384 u80 80) u104 104)⟩,⟨(R u91 Z1385 91),Z6410,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 (R u16 Z2467 16) 46),(R Z7790 u64 64),(R u46 (R u16 Z2467 16) 46),(R u46 (R u16 Z2467 16) 46)⟩,Z3582⟩,⟨⟨(R u16 Z653 16),Z5283,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1593,Z6713,Z1593,Z1593⟩,(R u117 Z2748 117),Z3830⟩,⟨⟨(R u90 Z901 90),(R Z5685 u109 109),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u68 Z1860 68),(R Z6991 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R u121 (R Z2945 u89 89) 121) u122 122),(R Z4482 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4668 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R Z5794 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1957,Z7107,Z1957,Z1957⟩,Z3052⟩,⟨⟨Z225,(R (R Z4835 u78 78) u96 96),Z225,Z225⟩,⟨Z1162,Z6122,Z1162,Z1162⟩,⟨Z2235,Z7644,Z2235,Z2235⟩,Z3357⟩,⟨⟨Z493,(R Z5034 u109 109),Z493,Z493⟩,⟨Z1450,Z6506,Z1450,Z1450⟩,Z2634,Z3644⟩,⟨⟨Z716,(R Z5520 u96 96),Z716,Z716⟩,⟨(R u65 Z1689 65),Z6798,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2806,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4744 u78 78) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5840 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2024 u104 104),Z7222,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R Z3100 u122 122)⟩,⟨⟨Z303,(R Z4854 u78 78),Z303,Z303⟩,⟨Z1196,Z6214,Z1196,Z1196⟩,⟨Z2278,(R Z7681 u64 64),Z2278,Z2278⟩,Z3420⟩,⟨⟨(R u4 Z560 4),Z5114,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1503,Z6594,Z1503,Z1503⟩,(R u120 Z2693 120),Z3727⟩,⟨⟨(R Z755 u80 80),(R Z5589 u96 96),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1776,Z6884,Z1776,Z1776⟩,(R u117 Z2848 117),(R (R Z4020 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4765 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1097,Z5982,Z1097,Z1097⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7333,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u4 Z335 4),(R (R Z4883 u78 78) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u90 Z1331 90),(R Z6284 u47 47),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u46 (R Z2369 u42 42) 46),(R Z7754 u104 104),(R u46 (R Z2369 u42 42) 46),(R u46 (R Z2369 u42 42) 46)⟩,Z3498⟩,⟨⟨Z609,(R Z5228 u112 112),Z609,Z609⟩,⟨Z1556,(R Z6666 u104 104),Z1556,Z1556⟩,(R u53 Z2735 53),Z3776⟩,⟨⟨Z811,(R Z5641 u96 96),Z811,Z811⟩,⟨(R u4 Z1827 4),(R Z6926 u104 104),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2920 57),(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4815 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1125,Z6050,Z1125,Z1125⟩,⟨(R Z2212 u47 47),(R Z7511 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3263⟩,⟨⟨(R u1 Z398 1),(R Z4930 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 (R Z1389 u89 89) 91),Z6430,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7831 u47 47) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3587⟩,⟨⟨Z658,(R Z5295 u112 112),Z658,Z658⟩,⟨(R u91 Z1597 91),Z6732,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u117 Z2752 117),Z3858⟩,⟨⟨Z917,(R Z5690 u112 112),Z917,Z917⟩,⟨(R u53 Z1883 53),Z7004,(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u57 Z3000 57),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4686,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R Z5801 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1973 u104 104),Z7119,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z3075 u64 64)⟩,⟨⟨Z250,(R Z4840 u78 78),Z250,Z250⟩,⟨Z1167,Z6138,Z1167,Z1167⟩,⟨Z2241,(R Z7649 u47 47),Z2241,Z2241⟩,Z3376⟩,⟨⟨(R u91 Z525 91),(R Z5039 u112 112),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1471,(R Z6532 u64 64),Z1471,Z1471⟩,Z2646,Z3689⟩,⟨⟨Z743,(R Z5552 u112 112),Z743,Z743⟩,⟨Z1706,Z6824,Z1706,Z1706⟩,(R u53 Z2820 53),Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4749 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5845 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2028 u104 104),Z7233,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z310,(R (R Z4868 u78 78) u109 109),Z310,Z310⟩,⟨(R Z1208 u56 56),Z6238,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u46 Z2304 46),(R Z7696 u64 64),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3427⟩,⟨⟨(R u4 Z566 4),(R Z5126 u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1510,Z6610,Z1510,Z1510⟩,(R u120 Z2705 120),Z3733⟩,⟨⟨(R u16 Z768 16),(R (R Z5601 u96 96) u112 112),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1788,Z6903,Z1788,Z1788⟩,(R u120 Z2900 120),(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4771 u78 78) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1103,Z6002,Z1103,Z1103⟩,⟨(R u106 Z2164 106),Z7344,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z4888 u78 78) u112 112),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z6354,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨Z2447,(R Z7762 u64 64),Z2447,Z2447⟩,Z3527⟩,⟨⟨Z621,(R (R Z5240 u96 96) u112 112),Z621,Z621⟩,⟨Z1563,Z6682,Z1563,Z1563⟩,(R u117 Z2739 117),Z3787⟩,⟨⟨(R u65 Z849 65),(R Z5646 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1834 4),Z6961,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2928 57),Z4398⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4820 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1129,Z6070,Z1129,Z1129⟩,⟨Z2219,(R Z7572 u104 104),Z2219,Z2219⟩,(R u120 Z3301 120)⟩,⟨⟨(R u65 Z424 65),Z4978,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,Z6456,Z1394,Z1394⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7841 u47 47) u64 64) u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3594⟩,⟨⟨(R u46 (R u16 Z665 16) 46),Z5305,(R u46 (R u16 Z665 16) 46),(R u46 (R u16 Z665 16) 46)⟩,⟨Z1608,Z6739,Z1608,Z1608⟩,(R u53 Z2761 53),Z3862⟩,⟨⟨(R u91 Z952 91),Z5706,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1907 117),(R Z7022 u104 104),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z3011 57),(R Z4528 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4727,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R (R Z5817 u109 109) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1977,Z7176,Z1977,Z1977⟩,Z3086⟩,⟨⟨Z270,(R Z4844 u78 78),Z270,Z270⟩,⟨Z1176,Z6162,Z1176,Z1176⟩,⟨Z2259,Z7655,Z2259,Z2259⟩,Z3386⟩,⟨⟨(R u91 Z538 91),Z5049,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1487,(R Z6546 u104 104),Z1487,Z1487⟩,Z2660,Z3694⟩,⟨⟨Z747,(R Z5566 u112 112),Z747,Z747⟩,⟨(R u106 Z1743 106),(R Z6845 u47 47),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u120 (R u117 Z2834 117) 120),(R Z3977 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4755 u78 78) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5852 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2052,(R Z7259 u104 104),Z2052,Z2052⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z323,(R Z4874 u78 78),Z323,Z323⟩,⟨(R u120 Z1221 120),Z6254,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u46 Z2352 46),(R Z7704 u64 64),(R u46 Z2352 46),(R u46 Z2352 46)⟩,Z3470⟩,⟨⟨(R u68 Z586 68),(R (R Z5165 u109 109) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1520,(R Z6628 u64 64),Z1520,Z1520⟩,(R u53 Z2721 53),Z3739⟩,⟨⟨(R u16 Z777 16),(R (R Z5629 u96 96) u109 109),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1813,(R Z6911 u104 104),Z1813,Z1813⟩,(R u120 (R Z2908 u104 104) 120),(R Z4040 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4776 u78 78) u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1110,(R Z6018 u47 47),Z1110,Z1110⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z7359 u47 47),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3243⟩,⟨⟨(R u4 Z353 4),(R Z4895 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1375 91),Z6374,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2451 u109 109) u112 112),(R (R Z7784 u47 47) u104 104),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3547⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5251 u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1573,(R (R Z6705 u47 47) u64 64),Z1573,Z1573⟩,(R u117 Z2743 117),Z3803⟩,⟨⟨Z887,(R Z5672 u109 109),Z887,Z887⟩,⟨(R u68 Z1848 68),Z6972,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2937 121),(R Z4459 u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4825 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1146,(R Z6090 u47 47),Z1146,Z1146⟩,⟨Z2223,(R Z7596 u64 64),Z2223,Z2223⟩,Z3331⟩,⟨⟨Z440,(R Z4988 u96 96),Z440,Z440⟩,⟨(R Z1420 u26 26),Z6466,(R Z1420 u26 26),(R Z1420 u26 26)⟩,Z2582,Z3614⟩,⟨⟨Z669,Z5312,Z669,Z669⟩,⟨(R u16 Z1614 16),Z6746,(R u16 Z1614 16),(R u16 Z1614 16)⟩,(R u120 (R u117 Z2781 117) 120),Z3874⟩,⟨⟨Z966,(R Z5732 u112 112),Z966,Z966⟩,⟨Z1924,Z7040,Z1924,Z1924⟩,(R u121 Z3028 121),Z4612⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24473 ok24473)
