import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s21389 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125351036682247) (lf 90117) (lf 90117)) (node (lf 11745452195) (lf 918829987938271278) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 855787292823371790) (lf 1712209) (lf 1712209)) (lf 958515)) (node (node (lf 5033287691) (lf 1135009369605242938) (lf 5033287691) (lf 5033287691)) (node (lf 1080961229026295952) (lf 126458199326806) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53332287348821) (lf 846773497975144484) (lf 53332287348821) (lf 53332287348821)) (lf 139104664395965)) (node (node (lf 83418980840614172431630340) (lf 688156) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8523341871) (lf 125352379449440) (lf 8523341871) (lf 8523341871)) (node (lf 134705812644005) (lf 990910677894529112) (lf 134705812644005) (lf 134705812644005)) (lf 3244321)) (node (node (lf 237593) (lf 112160789856286) (lf 237593) (lf 237593)) (node (lf 7047094345) (lf 127555966140515) (lf 7047094345) (lf 7047094345)) (lf 8389533805) (lf 3375461))) (node (node (node (lf 1335435) (lf 918828890909671468) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 125356405981236) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080978823360118984) (lf 1153011674492731412) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1859763)) (node (node (lf 918813498284261508) (lf 117655797940229) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 99517816152213) (lf 138553901154406) (lf 99517816152213) (lf 99517816152213)) (node (lf 1720522) (lf 140748629196838) (lf 1720522) (lf 1720522)) (lf 140754603065534)) (node (node (lf 1677910037) (lf 102262634922012) (lf 1677910037) (lf 1677910037)) (node (lf 516145) (lf 103364025933844) (lf 516145) (lf 516145)) (node (lf 9076870068535266394310) (lf 1153040265016705092) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457327)) (node (node (lf 55528894308389) (lf 927828390294700062) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679563) (lf 1022438076188426328) (lf 1679563) (lf 1679563)) (lf 16980484301) (lf 3457387))) (node (node (node (lf 188423) (lf 837768495663366196) (lf 188423) (lf 188423)) (node (lf 91277957943850287122169894) (lf 117660227125306) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51133264076821) (lf 1153040261795479572) (lf 51133264076821) (lf 51133264076821)) (lf 16443547829)) (node (node (lf 7600842263877932630150) (lf 131949449314311) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825639465) (lf 9298086866831360507980) (lf 3825639465) (lf 3825639465)) (node (lf 53332690001951) (lf 7969930285327948841008) (lf 53332690001951) (lf 53332690001951)) (lf 3211529)) (node (node (lf 32437673631771) (lf 125351037141020) (lf 32437673631771) (lf 32437673631771)) (node (lf 97926681115941660810297348) (lf 124807187562532) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738601) (lf 1153049062452035672) (lf 66527500738601) (lf 66527500738601)) (lf 3293509)) (node (node (lf 8486285992611741450374) (lf 95669054717996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301381) (lf 936825693675929612) (lf 121510062301381) (lf 121510062301381)) (lf 16175194319) (lf 3408249))) (node (node (node (lf 1253509) (lf 1089632) (lf 1253509) (lf 1253509)) (node (lf 8781505959783715651726) (lf 13825114190) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038939215151126) (lf 140747555454998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13872496543863466033208)) (node (node (lf 14027202705) (lf 1080958476085461020) (lf 14027202705) (lf 14027202705)) (node (lf 103366643826858) (lf 9298194954321929224270) (lf 103366643826858) (lf 103366643826858)) (node (lf 827491) (lf 8117450199120411656248) (lf 827491) (lf 827491)) (lf 3178773)) (node (node (lf 6375596059) (lf 125352379449372) (lf 6375596059) (lf 6375596059)) (node (lf 118211393151171) (lf 1022431476971077688) (lf 118211393151171) (lf 118211393151171)) (lf 909387) (lf 3424597)) (node (node (lf 12416524455) (lf 94566053838892) (lf 12416524455) (lf 12416524455)) (node (lf 52232238784527) (lf 1153040261258608652) (lf 52232238784527) (lf 52232238784527)) (lf 141303419363537) (lf 3441023)))) (node (node (node (node (lf 548871) (lf 8926461980) (lf 548871) (lf 548871)) (node (lf 12550758539) (lf 8486430111093989425198) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412361) (lf 1153029266276384782) (lf 53331750412361) (lf 53331750412361)) (lf 811091)) (node (node (lf 11476787339) (lf 1026933971449659399) (lf 11476787339) (lf 11476787339)) (node (lf 3959840787) (lf 15301640288) (lf 3959840787) (lf 3959840787)) (node (lf 103971162662587912732344344) (lf 7231952429390097743908) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1153060609204125884)) (node (node (lf 98966046916740) (lf 15435874332) (lf 98966046916740) (lf 98966046916740)) (node (lf 69823216705567) (lf 1022418279878557708) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003074085041039229092) (lf 17181409374) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227941)) (node (node (lf 794641) (lf 10603986974) (lf 794641) (lf 794641)) (node (lf 14564270279) (lf 1022435875822960708) (lf 14564270279) (lf 14564270279)) (lf 7315693645) (lf 3506533))) (node (node (node (lf 1597603) (lf 1026915281966759980) (lf 1597603) (lf 1597603)) (node (lf 103915460010125) (lf 837768493180338228) (lf 103915460010125) (lf 103915460010125)) (node (lf 1080978823225868432) (lf 1153018271562596372) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 8389599349)) (node (node (lf 1171471) (lf 125351037239303) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 17046683768) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332555767837) (lf 1153022671488221232) (lf 53332555767837) (lf 53332555767837)) (lf 17249059068)) (node (node (lf 204821) (lf 112158239719452) (lf 204821) (lf 204821)) (node (lf 4765294659) (lf 1022435872601735188) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 8117540284307098763344) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391803)) (node (node (lf 88255274414891845003001860) (lf 927828392710619166) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 1044959922884509788) (lf 1663171) (lf 1663171)) (lf 7584211047) (lf 3441009))) (node (node (node (lf 1237127) (lf 98964972765236) (lf 1237127) (lf 1237127)) (node (lf 105015240155307) (lf 12483231802) (lf 105015240155307) (lf 105015240155307)) (node (lf 102762974726248130400632852) (lf 855766396733440022) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121147495)) (node (node (lf 3288473615) (lf 10603446300) (lf 3288473615) (lf 3288473615)) (node (lf 12416614568) (lf 1026932871938179148) (lf 12416614568) (lf 12416614568)) (node (lf 69825364418639) (lf 8560262124484747264048) (lf 69825364418639) (lf 69825364418639)) (lf 3326217)) (node (node (lf 1946378253) (lf 139646433132572) (lf 1946378253) (lf 1946378253)) (node (lf 1026930679425286276) (lf 103365233893414) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132506789404841) (lf 3227975)) (node (node (lf 2751782949) (lf 113261241024556) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301325) (lf 7674638245168773726220) (lf 121510062301325) (lf 121510062301325)) (lf 16040911023) (lf 3187075))) (node (node (node (lf 1384593) (lf 15301927012) (lf 1384593) (lf 1384593)) (node (lf 26941189365801) (lf 126457662455886) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804250415303) (lf 855785088431357978) (lf 135804250415303) (lf 135804250415303)) (lf 1040507)) (node (node (lf 1812127763) (lf 11677319196) (lf 1812127763) (lf 1812127763)) (node (lf 139100906021037) (lf 1035945568885194836) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876195) (lf 972878680890736696) (lf 1876195) (lf 1876195)) (lf 3326229)) (node (node (lf 6375596047) (lf 1144040757645852700) (lf 6375596047) (lf 6375596047)) (node (lf 8486430125394151096454) (lf 1044959920468590648) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 109412288176133264657432618) (lf 3408215)) (node (node (lf 15637749925) (lf 810743596881182766) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644900102929465358) (lf 1153002877996924942) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 141303419314385) (lf 8926265351)))) (node (node (node (node (lf 286739) (lf 139646903238684) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 963865984212058158) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 1153040261392826382) (lf 62128917192777) (lf 62128917192777)) (lf 2023669)) (node (node (lf 42334217707533) (lf 125353251864660) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550824099) (lf 16912449632) (lf 12550824099) (lf 12550824099)) (node (lf 14564376728) (lf 1153035864822644772) (lf 14564376728) (lf 14564376728)) (lf 14093884496544902529086)) (node (node (lf 10256777031044749778950) (lf 17046683676) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 140200551768223) (lf 1022435872064864268) (lf 140200551768223) (lf 140200551768223)) (node (lf 1892455) (lf 972881979425620030) (lf 1892455) (lf 1892455)) (lf 3260711)) (node (node (lf 2885984291) (lf 10604183582) (lf 2885984291) (lf 2885984291)) (node (lf 15638012101) (lf 972891875365814352) (lf 15638012101) (lf 15638012101)) (lf 7315497005) (lf 3457383))) (node (node (node (lf 172037) (lf 11678031918) (lf 172037) (lf 172037)) (node (lf 8707655931444491223180) (lf 963869282746941492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1761491) (lf 8117396136133673811988) (lf 1761491) (lf 1761491)) (lf 8389566565)) (node (node (lf 96216999387275) (lf 1035953267547095140) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322458773) (lf 927843784262795322) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725718556749) (lf 972880885416919088) (lf 68725718556749) (lf 68725718556749)) (lf 3162371)) (node (node (lf 729113) (lf 963883575726948380) (lf 729113) (lf 729113)) (node (lf 13624729795) (lf 124806381305882) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 990906273539784784) (lf 57731273498665) (lf 57731273498665)) (lf 3350935)) (node (node (lf 8412526037914533249156) (lf 1035914782559600670) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 51132458688525) (lf 6051198665889813790732) (lf 51132458688525) (lf 51132458688525)) (lf 8523735143) (lf 3539313))) (node (node (node (lf 598023) (lf 98964099989511) (lf 598023) (lf 598023)) (node (lf 131404458762415) (lf 13690896460) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761367) (lf 828744801116946454) (lf 1761367) (lf 1761367)) (lf 7986798679)) (node (node (lf 5435957261) (lf 1134993975837704220) (lf 5435957261) (lf 5435957261)) (node (lf 101716906541208) (lf 1144026463994642508) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510338141) (lf 140749300285488) (lf 6510338141) (lf 6510338141)) (lf 3260685)) (node (node (lf 1946329101) (lf 125351037239324) (lf 1946329101) (lf 1946329101)) (node (lf 56630687948871) (lf 124807187660848) (lf 56630687948871) (lf 56630687948871)) (lf 1080992019110461608) (lf 3375437)) (node (node (lf 3288670245) (lf 125355869110316) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132676) (lf 8117396131735627300876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1974385) (lf 3416479))) (node (node (node (lf 1646761) (lf 1089656) (lf 1646761) (lf 1646761)) (node (lf 7583703085) (lf 786516) (lf 7583703085) (lf 7583703085)) (node (lf 135804116066455) (lf 104459913379866) (lf 135804116066455) (lf 135804116066455)) (lf 1711436586065756268)) (node (node (lf 12013723795) (lf 12080021532) (lf 12013723795) (lf 12013723795)) (node (lf 138551150198964) (lf 125352379449428) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876069) (lf 882809993186279486) (lf 1876069) (lf 1876069)) (lf 3277079)) (node (node (lf 52228882882575) (lf 1144052852273938460) (lf 52228882882575) (lf 52228882882575)) (node (lf 1646665) (lf 107764756799556) (lf 1646665) (lf 1646665)) (lf 1958115) (lf 3277145)) (node (node (lf 1400875) (lf 117659421818926) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 828740400520052750) (lf 114912858267791) (lf 114912858267791)) (lf 9445818464107210014928) (lf 98965106622492)))) (node (node (node (node (lf 1335429) (lf 783720902088310828) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 102266661453876) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178595533) (lf 6789077440436839301140) (lf 132505178595533) (lf 132505178595533)) (lf 2023651)) (node (node (lf 81000834017453136398098436) (lf 8053751815) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11363716797751741530148) (lf 15301804132) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14765670602) (lf 1153018272770555942) (lf 14765670602) (lf 14765670602)) (lf 141304358953151)) (node (node (lf 7895918115861830975622) (lf 102261024309276) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1144019321196232862) (lf 103363623280654) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 131407277777095) (lf 1153035866970128452) (lf 131407277777095) (lf 131407277777095)) (lf 3440941)) (node (node (lf 11476983971) (lf 918821191845249054) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 140751447810128) (lf 1663051) (lf 1663051)) (lf 16175177901) (lf 3342697))) (node (node (node (lf 1220741) (lf 1035923580733145134) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 1135006070466150452) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 140750106034196) (lf 1728659) (lf 1728659)) (lf 7852564533)) (node (node (lf 113811198697611) (lf 1135032459349426276) (lf 113811198697611) (lf 113811198697611)) (node (lf 9002839869819446395028) (lf 102262635233338) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980353229) (lf 1153025970023153712) (lf 16980353229) (lf 16980353229)) (lf 3514795)) (node (node (lf 14563877015) (lf 1135020364117164060) (lf 14563877015) (lf 14563877015)) (node (lf 55531042054213) (lf 124809334456346) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500754985) (lf 990910671586295896) (lf 66527500754985) (lf 66527500754985)) (lf 3547567)) (node (node (lf 10846892702916925472774) (lf 963857189729648670) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 100344827939107644646129676) (lf 7674512144379207122956) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8523735087) (lf 3473779))) (node (node (node (lf 598057) (lf 13825515598) (lf 598057) (lf 598057)) (node (lf 131404458745999) (lf 126457528238156) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232775720983) (lf 7969930271034297679894) (lf 52232775720983) (lf 52232775720983)) (lf 139654554501334)) (node (node (lf 11879456911) (lf 927836086473162780) (lf 11879456911) (lf 11879456911)) (node (lf 11585104751532957843482) (lf 963883578008715342) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321753) (lf 103366441812024) (lf 6510321753) (lf 6510321753)) (lf 3244303)) (node (node (lf 1302559) (lf 138546787385372) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768226848774) (lf 1044959919931719728) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 909421) (lf 3244369)) (node (node (lf 7046832169) (lf 918828887621337132) (lf 7046832169) (lf 7046832169)) (node (lf 1695823) (lf 140750105968652) (lf 1695823) (lf 1695823)) (lf 13577312605488510795824) (lf 3539325))) (node (node (node (lf 1812045835) (lf 102263507550266) (lf 1812045835) (lf 1812045835)) (node (lf 132503030833321) (lf 16912449620) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076770979996205891734) (lf 140751984590874) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1711436585663037532)) (node (node (lf 46731190542357) (lf 1035926877187244060) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341807) (lf 1135024762163822678) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076771388835266596) (lf 140750643232836) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244315)) (node (node (lf 104464276177038) (lf 8486285987109820284958) (lf 104464276177038) (lf 104464276177038)) (node (lf 7047028807) (lf 118759873077336) (lf 7047028807) (lf 7047028807)) (lf 1859755) (lf 3375457)) (node (node (lf 11745468587) (lf 11677925422) (lf 11745468587) (lf 11745468587)) (node (lf 8781587041621250719886) (lf 1153012773601722382) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 9445818464106941382832) (lf 112159112134684))))) (node (node (node (node (node (lf 155653) (lf 126452763508764) (lf 155653) (lf 155653)) (node (lf 12550791339) (lf 927837186387722286) (lf 12550791339) (lf 12550791339)) (node (lf 53331750412365) (lf 140750105985038) (lf 53331750412365) (lf 53331750412365)) (lf 974947)) (node (node (lf 9597722763) (lf 112159112298572) (lf 9597722763) (lf 9597722763)) (node (lf 1080961228892078224) (lf 131955757547606) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526426882133) (lf 7010555471708161441828) (lf 66526426882133) (lf 66526426882133)) (lf 139104127525053)) (node (node (lf 83418980840616371656237060) (lf 14362001436) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8523341855) (lf 1144052852273938528) (lf 8523341855) (lf 8523341855)) (node (lf 128108474179749) (lf 118759873036376) (lf 128108474179749) (lf 128108474179749)) (lf 3277089)) (node (node (lf 237585) (lf 113260301500446) (lf 237585) (lf 237585)) (node (lf 7047159881) (lf 127558584074344) (lf 7047159881) (lf 7047159881)) (lf 7584194637) (lf 3391845))) (node (node (node (lf 1597579) (lf 94566926155820) (lf 1597579) (lf 1597579)) (node (lf 103915728511117) (lf 126455917625396) (lf 103915728511117) (lf 103915728511117)) (node (lf 941365585509941392) (lf 6789194534027151147028) (lf 941365585509941392) (lf 941365585509941392)) (lf 1728691)) (node (node (lf 7527046280383705464964) (lf 117655797940231) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103916265447589) (lf 16107110512) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 846777896827027504) (lf 1810525) (lf 1810525)) (lf 140204243271870)) (node (node (lf 204823) (lf 927853678659469340) (lf 204823) (lf 204823)) (node (lf 466993) (lf 124807187431444) (lf 466993) (lf 466993)) (node (lf 9076870068535266394278) (lf 1153035867104346182) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375413)) (node (node (lf 55528894341157) (lf 7896134291938117009438) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893198019) (lf 1044959922616074328) (lf 13893198019) (lf 13893198019)) (lf 16980484269) (lf 3285391))) (node (node (node (lf 319495) (lf 918833288956182580) (lf 319495) (lf 319495)) (node (lf 91277957943850287122169870) (lf 12483035194) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933972254741) (lf 140747421237268) (lf 48933972254741) (lf 48933972254741)) (lf 138554908639412)) (node (node (lf 7600842271574514024582) (lf 138547391594616) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120639541) (lf 9371873843126332932172) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701903) (lf 1153035865627951152) (lf 69825498701903) (lf 69825498701903)) (lf 3227913)) (node (node (lf 85231410240267290920763402) (lf 126450682986524) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907571876035) (lf 1022435873675477028) (lf 125907571876035) (lf 125907571876035)) (node (lf 108807456308923179341512744) (lf 140752253075548) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342661)) (node (node (lf 1035920284480454790) (lf 7600842279266732589100) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323589) (lf 6789140486433576091660) (lf 130306155323589) (lf 130306155323589)) (lf 16175194287) (lf 3424633))) (node (node (node (lf 1384581) (lf 786439) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715618958) (lf 117661569302606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511405016791359471638) (lf 1153049058022850582) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 13872496543862660726840)) (node (node (lf 1204243) (lf 94566053412892) (lf 1204243) (lf 1204243)) (node (lf 104466155454634) (lf 9371981930616901648462) (lf 104466155454634) (lf 104466155454634)) (node (lf 843875) (lf 1153030368606601272) (lf 843875) (lf 843875)) (lf 3195157)) (node (node (lf 2080563215) (lf 1144039658134208540) (lf 2080563215) (lf 2080563215)) (node (lf 127007486173379) (lf 972878681226281016) (lf 127007486173379) (lf 127007486173379)) (lf 909355) (lf 3473749)) (node (node (lf 15637749927) (lf 1144008871808598060) (lf 15637749927) (lf 15637749927)) (node (lf 52232104534031) (lf 1153042460281896972) (lf 52232104534031) (lf 52232104534031)) (lf 132507191877809) (lf 3473791)))) (node (node (node (node (lf 155659) (lf 8053293063) (lf 155659) (lf 155659)) (node (lf 6862972516324592599178) (lf 9298086850338686091310) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192783) (lf 1153030365788028942) (lf 62128917192783) (lf 62128917192783)) (lf 811059)) (node (node (lf 13624270987) (lf 1135020364117164039) (lf 13624270987) (lf 13624270987)) (node (lf 12550840499) (lf 15435874400) (lf 12550840499) (lf 12550840499)) (node (lf 103972048137830297584074776) (lf 8117396144929766834212) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1139544861982818492)) (node (node (lf 98966248267908) (lf 16107044892) (lf 98966248267908) (lf 98966248267908)) (node (lf 105015911243935) (lf 103363489062924) (lf 105015911243935) (lf 105015911243935)) (node (lf 8707908163813707907236) (lf 891817186132803646) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309861)) (node (node (lf 10625756948515482959888) (lf 125354929586206) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 15638012103) (lf 1044959921273897028) (lf 15638012103) (lf 15638012103)) (lf 7315693613) (lf 3359079))) (node (node (node (lf 7158066364012550996100) (lf 1080958477495304236) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 918833286473154612) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 846777894947979284) (lf 1728595) (lf 1728595)) (lf 8121131109)) (node (node (lf 43433863667727) (lf 126452763508832) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025301) (lf 7600977394952135344186) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725987057741) (lf 855787295105073200) (lf 68725987057741) (lf 68725987057741)) (lf 141304291885296)) (node (node (lf 3825410069) (lf 1135019264605519900) (lf 3825410069) (lf 3825410069)) (node (lf 13356277955) (lf 1044959918052671508) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 972891875030270032) (lf 1908841) (lf 1908841)) (lf 3440955)) (node (node (lf 125905692598437) (lf 9298086841542593069086) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663115) (lf 17181728862) (lf 1663115) (lf 1663115)) (lf 8523751535) (lf 3457393))) (node (node (node (lf 1368199) (lf 1026919680013271092) (lf 1368199) (lf 1368199)) (node (lf 97318524510351) (lf 138550948364346) (lf 97318524510351) (lf 97318524510351)) (node (lf 102762974708232082422267924) (lf 82469680529430) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8121147479)) (node (node (lf 5435957263) (lf 927828389891653660) (lf 5435957263) (lf 5435957263)) (node (lf 12416614552) (lf 1080976068271931468) (lf 12416614552) (lf 12416614552)) (node (lf 69825364353055) (lf 1153040263674527792) (lf 69825364353055) (lf 69825364353055)) (lf 3178765)) (node (node (lf 6241361947) (lf 117654187327516) (lf 6241361947) (lf 6241361947)) (node (lf 1026932878448541828) (lf 1022431475763118118) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 132506789388489) (lf 3260743)) (node (node (lf 3288670247) (lf 11543412780) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323533) (lf 1153018271025725452) (lf 130306155323533) (lf 130306155323533)) (lf 17114718415) (lf 3219847))) (node (node (node (lf 1646737) (lf 15435874309) (lf 1646737) (lf 1646737)) (node (lf 3288719405) (lf 13825409102) (lf 3288719405) (lf 3288719405)) (node (lf 119311441649815) (lf 101161378447386) (lf 119311441649815) (lf 119311441649815)) (lf 1007675)) (node (node (lf 10134659219) (lf 95663954444316) (lf 10134659219) (lf 10134659219)) (node (lf 139100905971885) (lf 117655797940308) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892579) (lf 1153040264211398712) (lf 1892579) (lf 1892579)) (lf 3162391)) (node (node (lf 6375858207) (lf 131949449314332) (lf 6375858207) (lf 6375858207)) (node (lf 8486466154191170060422) (lf 140752723574840) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1958125) (lf 3424599)) (node (node (lf 12416589993) (lf 102266258800686) (lf 12416589993) (lf 12416589993)) (node (lf 114912858300615) (lf 675618011176157198) (lf 114912858300615) (lf 114912858300615)) (lf 141303419314353) (lf 94566925828124)))) (node (node (node (node (lf 548899) (lf 139646432673799) (lf 548899) (lf 548899)) (node (lf 11068532859376786292772) (lf 1026916379263762478) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 101553310987325458780586000) (lf 1153042460416114702) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2007267)) (node (node (lf 42334217805837) (lf 125351037140999) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824083) (lf 17046683744) (lf 12550824083) (lf 12550824083)) (node (lf 119311374549144) (lf 972867685774458916) (lf 119311374549144) (lf 119311374549144)) (lf 14093884496544902398014)) (node (node (lf 118208171548823) (lf 918836583665713180) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015844126878) (lf 1022438071088152588) (lf 105015844126878) (lf 105015844126878)) (node (lf 57731273252903) (lf 1153040264614051902) (lf 57731273252903) (lf 57731273252903)) (lf 3309863)) (node (node (lf 11208532131) (lf 138549069316126) (lf 11208532131) (lf 11208532131)) (node (lf 14564335817) (lf 1022435876628267088) (lf 14564335817) (lf 14564335817)) (lf 16175177957) (lf 3178857))) (node (node (node (lf 303109) (lf 11678048302) (lf 303109) (lf 303109)) (node (lf 8707709976289488486540) (lf 1026919677798645812) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134467) (lf 8560117993903508357140) (lf 14430134467) (lf 14430134467)) (lf 8389566549)) (node (node (lf 96217938927759) (lf 1080989263820882020) (lf 96217938927759) (lf 96217938927759)) (node (lf 6936804533563976614036) (lf 927843785873408058) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51132995575837) (lf 103365904941104) (lf 51132995575837) (lf 51132995575837)) (lf 3195139)) (node (node (lf 5973155865) (lf 113256140750876) (lf 5973155865) (lf 5973155865)) (node (lf 14161600707) (lf 124806918242330) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 1153042464845299792) (lf 66528037642343) (lf 66528037642343)) (lf 3375425)) (node (node (lf 8412526040113757855876) (lf 86869472346142) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535388872717) (lf 6493920523659648335884) (lf 44535388872717) (lf 44535388872717)) (lf 7449927759) (lf 3359091))) (node (node (node (lf 204817) (lf 1135006071070359604) (lf 204817) (lf 204817)) (node (lf 131403519221903) (lf 117661435084876) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232775721043) (lf 1153022669743390742) (lf 52232775721043) (lf 52232775721043)) (lf 17114783975)) (node (node (lf 401425) (lf 783720896249823260) (lf 401425) (lf 401425)) (node (lf 1531963) (lf 9372081008709192351820) (lf 1531963) (lf 1531963)) (node (lf 53332690018385) (lf 1153049059767681072) (lf 53332690018385) (lf 53332690018385)) (lf 3293453)) (node (node (lf 6241361941) (lf 126450683084828) (lf 6241361941) (lf 6241361941)) (node (lf 98530627489893313900199942) (lf 936845486160740400) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1049465172316979368) (lf 3457357)) (node (node (lf 3825541157) (lf 126455380754476) (lf 3825541157) (lf 3825541157)) (node (lf 8707800064226900869260) (lf 1153022669072302092) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129454063665) (lf 3441021))) (node (node (node (lf 7379454317793767374980) (lf 16912449541) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7583703081) (lf 15301640276) (lf 7583703081) (lf 7583703081)) (node (lf 1108004270019068102) (lf 972891874627551258) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1711436586065756252)) (node (node (lf 14161207443) (lf 918833285130780700) (lf 14161207443) (lf 14161207443)) (node (lf 138551150198956) (lf 126451891093588) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731139018789) (lf 972881985733853246) (lf 57731139018789) (lf 57731139018789)) (lf 3293463)) (node (node (lf 105014031999119) (lf 774706003769131038) (lf 105014031999119) (lf 105014031999119)) (node (lf 4899528773) (lf 124807724630084) (lf 4899528773) (lf 4899528773)) (lf 1958091) (lf 3342681)) (node (node (lf 3154485291) (lf 11677728814) (lf 3154485291) (lf 3154485291)) (node (lf 131405666967695) (lf 78071634018318) (lf 131405666967695) (lf 131405666967695)) (lf 9445818464107210014896) (lf 1089564)))) (node (node (node (node (lf 1138823) (lf 810742499852582956) (lf 1138823) (lf 1138823)) (node (lf 95119232770189) (lf 12080283700) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858316945) (lf 103364025335828) (lf 114912858316945) (lf 114912858316945)) (lf 2023635)) (node (node (lf 112711552835723) (lf 138546787287047) (lf 112711552835723) (lf 112711552835723)) (node (lf 11363716797751741530132) (lf 138553766936676) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1802450) (lf 7969930279830390702118) (lf 1802450) (lf 1802450)) (lf 141304358887615)) (node (node (lf 963853893275631750) (lf 1026922976333217820) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 139650795946142) (lf 124807187382286) (lf 139650795946142) (lf 139650795946142)) (node (lf 135805324288167) (lf 8117540277710028996676) (lf 135805324288167) (lf 135805324288167)) (lf 3457325)) (node (node (lf 12013854883) (lf 8486421095098641645598) (lf 12013854883) (lf 12013854883)) (node (lf 5302231115) (lf 140752723771472) (lf 5302231115) (lf 5302231115)) (lf 16980484325) (lf 3359083))) (node (node (node (lf 1351813) (lf 1080959577006932014) (lf 1351813) (lf 1351813)) (node (lf 26941189349391) (lf 112162668904506) (lf 26941189349391) (lf 26941189349391)) (node (lf 48933972369477) (lf 1153029266679037972) (lf 48933972369477) (lf 48933972369477)) (lf 7852433461)) (node (node (lf 113811198828687) (lf 1080990363332509798) (lf 113811198828687) (lf 113811198828687)) (node (lf 9002857884217955877012) (lf 8412643151291691417676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16913244364) (lf 8117450194722365145136) (lf 16913244364) (lf 16913244364)) (lf 3547567)) (node (node (lf 12416393365) (lf 1144027563506122780) (lf 12416393365) (lf 12416393365)) (node (lf 55531042086981) (lf 127558583386138) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642341) (lf 8560280160873489334360) (lf 66528037642341) (lf 66528037642341)) (lf 3178821)) (node (node (lf 88859811084653856798556166) (lf 86869472444446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301387) (lf 8559955859918876213260) (lf 121510062301387) (lf 121510062301387)) (lf 7449731119) (lf 3539315))) (node (node (node (lf 79791760605869320014184452) (lf 1089620) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7010555477762724118670) (lf 13691191372) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106488855) (lf 1153035863883120662) (lf 48934106488855) (lf 48934106488855)) (lf 66527500640313)) (node (node (lf 14026940559) (lf 94563637493788) (lf 14026940559) (lf 14026940559)) (node (lf 105016045559979) (lf 1026933971449806926) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321745) (lf 140750106329144) (lf 6510321745) (lf 6510321745)) (lf 3260687)) (node (node (lf 2080595991) (lf 139646433230876) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 140752723509296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 893027) (lf 3260753)) (node (node (lf 7046897705) (lf 918828888426643500) (lf 7046897705) (lf 7046897705)) (node (lf 44535523139599) (lf 7969930265536739541004) (lf 44535523139599) (lf 44535523139599)) (lf 13577312605488242360368) (lf 3359103))) (node (node (node (lf 2885787659) (lf 1026922978548154426) (lf 2885787659) (lf 2885787659)) (node (lf 797232803100295312) (lf 17046683732) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1108004270018969750) (lf 17180639258) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 141304224653533)) (node (node (lf 46732801187861) (lf 12482723868) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341791) (lf 1026938370838528086) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132933) (lf 972891881338503248) (lf 130307766132933) (lf 130307766132933)) (lf 3277083)) (node (node (lf 253981) (lf 783713204634501150) (lf 253981) (lf 253981)) (node (lf 5436416069) (lf 124809066807384) (lf 5436416069) (lf 5436416069)) (lf 1663147) (lf 3473761)) (node (node (lf 11611234467) (lf 138550143057966) (lf 11611234467) (lf 11611234467)) (node (lf 1071971074416656526) (lf 1153018271159943182) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 9445818463007429755056) (lf 8926167068))))) (node (node (node (node (node (lf 90119) (lf 126450682527751) (lf 90119) (lf 90119)) (node (lf 11745452171) (lf 7896134300734210031662) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434573) (lf 855762000834707470) (lf 62127843434573) (lf 62127843434573)) (lf 974931)) (node (node (lf 11476770955) (lf 112159246516300) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 14362280022) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 1153018272636338212) (lf 66526963769431) (lf 66526963769431)) (lf 1153060609204256988)) (node (node (lf 83572884127876) (lf 786460) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638576082975) (lf 9371981942711529554020) (lf 34638576082975) (lf 34638576082975)) (node (lf 134705543946405) (lf 1044953873423073368) (lf 134705543946405) (lf 134705543946405)) (lf 3178789)) (node (node (lf 794653) (lf 10603888670) (lf 794653) (lf 794653)) (node (lf 13490512069) (lf 17181409379) (lf 13490512069) (lf 13490512069)) (lf 7584194605) (lf 3424613))) (node (node (node (lf 1335443) (lf 94566926254124) (lf 1335443) (lf 1335443)) (node (lf 130304812916909) (lf 12080578612) (lf 130304812916909) (lf 130304812916909)) (node (lf 1080978823360118928) (lf 846773496901402644) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1108019663920054450)) (node (node (lf 918828891447050372) (lf 1135024762163740679) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916265447573) (lf 138554572243056) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332555767885) (lf 7231952435987167510576) (lf 53332555767885) (lf 53332555767885)) (lf 141304359002353)) (node (node (lf 3825410071) (lf 112156629106716) (lf 3825410071) (lf 3825410071)) (node (lf 175926021652528) (lf 1022424877485293588) (lf 175926021652528) (lf 175926021652528)) (node (lf 8781695141208057757862) (lf 1153040265150922822) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424565)) (node (node (lf 88253503491431971867082756) (lf 927828391100006430) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1695947) (lf 140751984681048) (lf 1695947) (lf 1695947)) (lf 15906480301) (lf 3375473))) (node (node (node (lf 581639) (lf 98964972666932) (lf 581639) (lf 581639)) (node (lf 91277957943849737030778894) (lf 125356808634426) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995510293) (lf 1153049057888632852) (lf 51132995510293) (lf 51132995510293)) (lf 2023543)) (node (node (lf 1140973581) (lf 774706000279355420) (lf 1140973581) (lf 1140973581)) (node (lf 8120639529) (lf 112156629172300) (lf 8120639529) (lf 8120639529)) (node (lf 53332689936415) (lf 8117540266714912718896) (lf 53332689936415) (lf 53332689936415)) (lf 3260681)) (node (node (lf 10404098780955983101962) (lf 131948912214044) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 918844288368394372) (lf 140752723410980) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751456828358694338600) (lf 140753058463838) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162439)) (node (node (lf 1035923583082487942) (lf 98967589650476) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912724033677) (lf 1153011673955860492) (lf 114912724033677) (lf 114912724033677)) (lf 17114718439) (lf 3449251))) (node (node (node (lf 1646725) (lf 1106016) (lf 1646725) (lf 1646725)) (node (lf 8781505959233624260750) (lf 13825212494) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748167) (lf 140749299908634) (lf 119311441748167) (lf 119311441748167)) (lf 13872496542763149099064)) (node (node (lf 1543675923) (lf 1135001672419213340) (lf 1543675923) (lf 1543675923)) (node (lf 103916399665325) (lf 9298239990318203011150) (lf 103916399665325) (lf 103916399665325)) (node (lf 811075) (lf 1153035866164822072) (lf 811075) (lf 811075)) (lf 3277077)) (node (node (lf 4228112407) (lf 1080990361923141660) (lf 4228112407) (lf 4228112407)) (node (lf 127008023109831) (lf 1022435875017654328) (lf 127008023109831) (lf 127008023109831)) (lf 811051) (lf 3490133)) (node (node (lf 11879653541) (lf 1080958476622889004) (lf 11879653541) (lf 11879653541)) (node (lf 52232104501263) (lf 140746884366348) (lf 52232104501263) (lf 52232104501263)) (lf 141303419347153) (lf 3506559)))) (node (node (node (node (lf 286731) (lf 138547391594524) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 95663954755630) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 1153035863346249742) (lf 62127843418185) (lf 62127843418185)) (lf 679987)) (node (node (lf 909820592747806859) (lf 8926265428) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12148170915) (lf 16107044960) (lf 12148170915) (lf 12148170915)) (node (lf 14564376776) (lf 1153022670682914852) (lf 14564376776) (lf 14564376776)) (lf 2089087)) (node (node (lf 10256524826167014998022) (lf 983068) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 140200551866543) (lf 124807187365900) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003056068993060733092) (lf 936853182406590526) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162407)) (node (node (lf 1335331) (lf 126454441230366) (lf 1335331) (lf 1335331)) (node (lf 14027399365) (lf 140752723673156) (lf 14027399365) (lf 14027399365)) (lf 8389501005) (lf 3408231))) (node (node (node (lf 1089541) (lf 94566926450732) (lf 1089541) (lf 1089541)) (node (lf 6936768500368374268044) (lf 927840485727911988) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 7231952420594004721684) (lf 5839167571) (lf 5839167571)) (lf 8121131093)) (node (node (lf 81604190059559036492267526) (lf 8053850119) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915996881045) (lf 918836585008037946) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332555702301) (lf 882808892869345328) (lf 53332555702301) (lf 53332555702301)) (lf 17249059056)) (node (node (lf 5972893717) (lf 1144026463994478620) (lf 5972893717) (lf 5972893717)) (node (lf 13624713411) (lf 140752723279892) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 8560262142076933308496) (lf 62129454243941) (lf 62129454243941)) (lf 3473723)) (node (node (lf 125906229502117) (lf 963857187447930910) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 140753059471464) (lf 1679437) (lf 1679437)) (lf 7584211023) (lf 3482023))) (node (node (node (lf 1630343) (lf 1080962875541815348) (lf 1630343) (lf 1630343)) (node (lf 105015240155303) (lf 139650460008506) (lf 105015240155303) (lf 105015240155303)) (node (lf 102762974726246480931749908) (lf 140747554897942) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8523800679)) (node (node (lf 139277) (lf 86867055984668) (lf 139277) (lf 139277)) (node (lf 101716906541208) (lf 112158239883340) (lf 101716906541208) (lf 101716906541208)) (node (lf 12913153249393488019486) (lf 990888681353740336) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3195149)) (node (node (lf 15944730714125) (lf 1080981565829988380) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878649892996) (lf 1022435873809694758) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 132506789388457) (lf 3293511)) (node (node (lf 3825541159) (lf 117659287601196) (lf 3825541159) (lf 3825541159)) (node (lf 121509793800333) (lf 846777894411108364) (lf 121509793800333) (lf 121509793800333)) (lf 17114718383) (lf 3375485))) (node (node (node (lf 1384601) (lf 15436128358) (lf 1384601) (lf 1384601)) (node (lf 3288719377) (lf 138552290541646) (lf 3288719377) (lf 3288719377)) (node (lf 135804250415255) (lf 140749836845082) (lf 135804250415255) (lf 135804250415255)) (lf 2072701)) (node (node (lf 12013707411) (lf 1026916379263352860) (lf 12013707411) (lf 12013707411)) (node (lf 103916332548268) (lf 8053850196) (lf 103916332548268) (lf 103916332548268)) (node (lf 1859779) (lf 140749837156408) (lf 1859779) (lf 1859779)) (lf 3211543)) (node (node (lf 17044242358287) (lf 138546787581980) (lf 17044242358287) (lf 17044242358287)) (node (lf 8486466157489772093574) (lf 104466221916222) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1941707) (lf 3178841)) (node (node (lf 15637815465) (lf 112161863598126) (lf 15637815465) (lf 15637815465)) (node (lf 114912858300559) (lf 675618015739559950) (lf 114912858300559) (lf 114912858300559)) (lf 132506789224625) (lf 95666437472284)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10604290078) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532859376786292748) (lf 1035923578652721198) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 101553901283135817486237712) (lf 140747018584078) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2007251)) (node (node (lf 80999653353768227677749252) (lf 131950321729620) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 126459138850916) (lf 1482805) (lf 1482805)) (node (lf 119311374549144) (lf 1153040262869221412) (lf 119311374549144) (lf 119311374549144)) (lf 14093884496544365527102)) (node (node (lf 118208171532435) (lf 927843783054671900) (lf 118208171532435) (lf 118208171532435)) (node (lf 139650796044462) (lf 1044959917515800588) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563847118798918) (lf 140750239809598) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326247)) (node (node (lf 11476967587) (lf 139648580960286) (lf 11476967587) (lf 11476967587)) (node (lf 15638077641) (lf 1022438075651555408) (lf 15638077641) (lf 15638077641)) (lf 16980517101) (lf 3211625))) (node (node (node (lf 565253) (lf 95666437783598) (lf 565253) (lf 565253)) (node (lf 8707709974640019669132) (lf 1035926877187604532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 1153022669609173012) (lf 14430134419) (lf 14430134419)) (lf 8389566517)) (node (node (lf 113810124972175) (lf 125353252028516) (lf 113810124972175) (lf 113810124972175)) (node (lf 9002857885867424759972) (lf 102262635135034) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725718556701) (lf 1044938479454978096) (lf 68725718556701) (lf 68725718556701)) (lf 3293443)) (node (node (lf 10268893333) (lf 1080977167783411740) (lf 10268893333) (lf 10268893333)) (node (lf 1613893) (lf 12617277466) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 140751447769168) (lf 62129454243913) (lf 62129454243913)) (lf 3408193)) (node (node (lf 1368103) (lf 963857188119035934) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 846758103201513484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449927727) (lf 3391859))) (node (node (node (lf 335889) (lf 12483338298) (lf 335889) (lf 335889)) (node (lf 105015105904783) (lf 13690994764) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232775721031) (lf 140750106050582) (lf 52232775721031) (lf 52232775721031)) (lf 17114783959)) (node (node (lf 663569) (lf 11543085084) (lf 663569) (lf 663569)) (node (lf 11585104751532957909034) (lf 113256140800078) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510338137) (lf 936852088934760504) (lf 6510338137) (lf 6510338137)) (lf 3162383)) (node (node (lf 6241361933) (lf 131948912312348) (lf 6241361933) (lf 6241361933)) (node (lf 98531217785703672605851654) (lf 1022431476434206768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1080992019110232232) (lf 3490125)) (node (node (lf 7046766629) (lf 11543707692) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132620) (lf 855787292689154060) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13577312605488510992464) (lf 3473789))) (node (node (node (lf 1138699) (lf 16912523388) (lf 1138699) (lf 1138699)) (node (lf 7583703057) (lf 15435874388) (lf 7583703057) (lf 7583703057)) (node (lf 972895731106496662) (lf 140751447654426) (lf 972895731106496662) (lf 972895731106496662)) (lf 1711436586065690716)) (node (node (lf 945853788350218387) (lf 98962489376796) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 138551150149804) (lf 1026938369496318038) (lf 138551150149804) (lf 138551150149804)) (node (lf 107598678076773038304280644) (lf 104466221875262) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326231)) (node (node (lf 10671538318) (lf 7600842271570151194654) (lf 10671538318) (lf 10671538318)) (node (lf 5436416071) (lf 108864268427334) (lf 5436416071) (lf 5436416071)) (lf 1958059) (lf 3244383)) (node (node (lf 3959791659) (lf 125356003328046) (lf 3959791659) (lf 3959791659)) (node (lf 1071971074416656582) (lf 140747018027022) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 8892402629997261095088) (lf 1105948)))) (node (node (node (node (lf 1597575) (lf 11543814188) (lf 1597575) (lf 1597575)) (node (lf 103915460059277) (lf 117659824472116) (lf 103915460059277) (lf 103915460059277)) (node (lf 132505178595529) (lf 936830091722440724) (lf 132505178595529) (lf 132505178595529)) (lf 2023603)) (node (node (lf 112711552868493) (lf 117654187327495) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740197) (lf 139653278580836) (lf 101716973740197) (lf 101716973740197)) (node (lf 1802442) (lf 1153035864956862502) (lf 1802442) (lf 1802442)) (lf 140754603131118)) (node (node (lf 963857191877664902) (lf 1035930175722176540) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4228325425) (lf 140752723230734) (lf 4228325425) (lf 4228325425)) (node (lf 128108608413863) (lf 972885277960503364) (lf 128108608413863) (lf 128108608413863)) (lf 3522861)) (node (node (lf 12013887651) (lf 918821193455861790) (lf 12013887651) (lf 12013887651)) (node (lf 5167996995) (lf 140751448006736) (lf 5167996995) (lf 5167996995)) (lf 15906676941) (lf 3391851))) (node (node (node (lf 1613957) (lf 95666438078510) (lf 1613957) (lf 1613957)) (node (lf 34637904994343) (lf 113262180548666) (lf 34637904994343) (lf 34637904994343)) (node (lf 48933972369429) (lf 1153035863748902932) (lf 48933972369429) (lf 48933972369429)) (lf 16980549861)) (node (node (lf 6420178585566483398790) (lf 126452763656294) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424645268) (lf 8486430127586663841868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332690001999) (lf 1153029268558086192) (lf 53332690001999) (lf 53332690001999)) (lf 3383707)) (node (node (lf 14563877013) (lf 117653516222492) (lf 14563877013) (lf 14563877013)) (node (lf 97926090784102505085681668) (lf 1022418281489170468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454227529) (lf 1153042465382170712) (lf 62129454227529) (lf 62129454227529)) (lf 3195205)) (node (node (lf 10847144904496058220550) (lf 1134993975838244894) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082829) (lf 1153003977374351372) (lf 114912724082829) (lf 114912724082829)) (lf 16175194343) (lf 3252619))) (node (node (node (lf 1384583) (lf 1106004) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715651750) (lf 138552156323916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641372183) (lf 972859989193064470) (lf 52232641372183) (lf 52232641372183)) (lf 13872496543863466164312)) (node (node (lf 11879456909) (lf 963864884028997660) (lf 11879456909) (lf 11879456909)) (node (lf 855787295844221098) (lf 113257751511118) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510288977) (lf 1153025970560024632) (lf 6510288977) (lf 6510288977)) (lf 3293455)) (node (node (lf 2080595983) (lf 1035953265466703900) (lf 2080595983) (lf 2080595983)) (node (lf 127007486189767) (lf 103366441852984) (lf 127007486189767) (lf 127007486189767)) (lf 892971) (lf 3342673)) (node (node (lf 11342766245) (lf 1135001672419541036) (lf 11342766245) (lf 11342766245)) (node (lf 52232238784583) (lf 1153035863212032012) (lf 52232238784583) (lf 52232238784583)) (lf 13577312604388730732592) (lf 3383707))) (node (node (node (lf 5033271307) (lf 1080966174076698682) (lf 5033271307) (lf 5033271307)) (node (lf 1080961229026328744) (lf 14362083414) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1108003719927611542) (lf 140753058463770) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304224653501)) (node (node (lf 83417800140907063963435012) (lf 13690830876) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8523341883) (lf 1035953265466703968) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132901) (lf 114361826525264) (lf 130307766132901) (lf 130307766132901)) (lf 3178785)) (node (node (lf 6509813789) (lf 810734800788160542) (lf 6509813789) (lf 6509813789)) (node (lf 5973286981) (lf 120958896332892) (lf 5973286981) (lf 5973286981)) (lf 1071986468854513834) (lf 3490145)) (node (node (lf 12550774955) (lf 139649654702126) (lf 12550774955) (lf 12550774955)) (node (lf 1071971074416623758) (lf 828740403070435342) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 974965) (lf 6442680327))))) (node (node (node (node (node (lf 155655) (lf 131950321729564) (lf 155655) (lf 155655)) (node (lf 12550758563) (lf 927837187193028654) (lf 12550758563) (lf 12550758563)) (node (lf 44535523155985) (lf 1153025967741452302) (lf 44535523155985) (lf 44535523155985)) (lf 974899)) (node (node (lf 13624254603) (lf 112159112495180) (lf 13624254603) (lf 13624254603)) (node (lf 3959857203) (lf 138552827412566) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 846777896021721124) (lf 66526963769429) (lf 66526963769429)) (lf 1153060609204256956)) (node (node (lf 810731505810817156) (lf 15301640220) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823216705583) (lf 124803965206540) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229124) (lf 140751985410136) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195173)) (node (node (lf 794649) (lf 117658348077086) (lf 794649) (lf 794649)) (node (lf 14027399367) (lf 1022431477776384068) (lf 14027399367) (lf 14027399367)) (lf 8389501029) (lf 3457381))) (node (node (node (lf 1597587) (lf 94567060471852) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 138550545711156) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080978823360086160) (lf 8117360107336654782484) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2007157)) (node (node (lf 918828891648401540) (lf 125351037239301) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973625493) (lf 16912449656) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057749) (lf 8560118009296671146032) (lf 68725987057749) (lf 68725987057749)) (lf 141304291885296)) (node (node (lf 5972893719) (lf 1080976068271767580) (lf 5972893719) (lf 5972893719)) (node (lf 1597507) (lf 1022431474555158548) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 140750776680518) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359035)) (node (node (lf 88255274378863047984037892) (lf 8486430102297896402974) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893197963) (lf 140752723837016) (lf 13893197963) (lf 13893197963)) (lf 1957999) (lf 3408241))) (node (node (node (lf 1171591) (lf 98961684070407) (lf 1171591) (lf 1171591)) (node (lf 97318524510375) (lf 126456320278586) (lf 97318524510375) (lf 97318524510375)) (node (lf 102762974726248130400632900) (lf 828744798566563862) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523817079)) (node (node (lf 139279) (lf 810734797835190300) (lf 139279) (lf 139279)) (node (lf 8120639513) (lf 1135019264605585484) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701855) (lf 972874282844225584) (lf 69825498701855) (lf 69825498701855)) (lf 3293449)) (node (node (lf 1946378261) (lf 8053751836) (lf 1946378261) (lf 1946378261)) (node (lf 8412634141899923931268) (lf 1022418281623388198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132506789404901) (lf 3211591)) (node (node (lf 1384489) (lf 112161729380396) (lf 1384489) (lf 1384489)) (node (lf 130306960662733) (lf 6789194529629104635916) (lf 130306960662733) (lf 130306960662733)) (lf 16040911055) (lf 3473785))) (node (node (node (lf 1253521) (lf 15301910628) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 125358150811726) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 103366441500698) (lf 119311441748119) (lf 119311441748119)) (lf 1024123)) (node (node (lf 1812111379) (lf 1144008871808172060) (lf 1812111379) (lf 1812111379)) (node (lf 139100906021045) (lf 1026938369496236116) (lf 139100906021045) (lf 139100906021045)) (node (lf 811043) (lf 8117540271112959230008) (lf 811043) (lf 811043)) (lf 3293461)) (node (node (lf 6375596055) (lf 126451891093532) (lf 6375596055) (lf 6375596055)) (node (lf 7896134315035445444742) (lf 1022438074040942648) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 614443) (lf 3359063)) (node (node (lf 12416524453) (lf 98967723868206) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929465414) (lf 1153049057351761932) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507057660081) (lf 3539327)))) (node (node (node (node (lf 548875) (lf 139646432673797) (lf 548875) (lf 548875)) (node (lf 26941055131661) (lf 1135002771931168814) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 972855591146553358) (lf 62128917192781) (lf 62128917192781)) (lf 111830139851395718072385586)) (node (node (lf 1155085) (lf 6443139079) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 983136) (lf 12148170899) (lf 12148170899)) (node (lf 119311374549144) (lf 7969930278730879074340) (lf 119311374549144) (lf 119311374549144)) (lf 14093884496544902529118)) (node (node (lf 84023517438318590189256710) (lf 16912449564) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200551866527) (lf 1022431474018287628) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003074083391570215076) (lf 8117540274411494113342) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227943)) (node (node (lf 2617548835) (lf 131951999451166) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 1022435875957178438) (lf 14564270277) (lf 14564270277)) (lf 8389500973) (lf 3424615))) (node (node (node (lf 106501) (lf 1135001673023848492) (lf 106501) (lf 106501)) (node (lf 8707709976289488486564) (lf 1026919677798547508) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704933395) (lf 7969822183543728963604) (lf 5704933395) (lf 5704933395)) (lf 8121131061)) (node (node (lf 81605370651179753903570950) (lf 139646903238752) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 134702859460757) (lf 927843783457488954) (lf 134702859460757) (lf 134702859460757)) (node (lf 68725987057693) (lf 936852088397889584) (lf 68725987057693) (lf 68725987057693)) (lf 17249042672)) (node (node (lf 466969) (lf 113255335444508) (lf 466969) (lf 466969)) (node (lf 14161584323) (lf 103364160151574) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 1153040265822011472) (lf 66527500755045) (lf 66527500755045)) (lf 3522875)) (node (node (lf 6641602578041397330052) (lf 86867861733406) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 42336231399437) (lf 846754804666581004) (lf 42336231399437) (lf 42336231399437)) (lf 7584210991) (lf 3506545))) (node (node (node (lf 204807) (lf 98964972961844) (lf 204807) (lf 204807)) (node (lf 105015240155279) (lf 113263388508236) (lf 105015240155279) (lf 105015240155279)) (node (lf 102762974726248130400518164) (lf 1153018271696814102) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8523800663)) (node (node (lf 3288473613) (lf 86867861291036) (lf 3288473613) (lf 3288473613)) (node (lf 12416516248) (lf 1135019264605683788) (lf 12416516248) (lf 12416516248)) (node (lf 53332690051161) (lf 1153042462697816112) (lf 53332690051161) (lf 53332690051161)) (lf 3244301)) (node (node (lf 51129237069845) (lf 117655797940252) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630279) (lf 103365904982064) (lf 1630279) (lf 1630279)) (lf 1080992019110461640) (lf 3342663)) (node (node (lf 7046766631) (lf 11543511084) (lf 7046766631) (lf 7046766631)) (node (lf 130306960629901) (lf 7674674273965792755724) (lf 130306960629901) (lf 130306960629901)) (lf 16040714415) (lf 3391869))) (node (node (node (lf 1646745) (lf 16107217008) (lf 1646745) (lf 1646745)) (node (lf 7583703087) (lf 14362001492) (lf 7583703087) (lf 7583703087)) (node (lf 118211661586583) (lf 17181409306) (lf 118211661586583) (lf 118211661586583)) (lf 14020088513050675347548)) (node (node (lf 14161191059) (lf 1035923578652311580) (lf 14161191059) (lf 14161191059)) (node (lf 1135011022429913260) (lf 1035953265466703956) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859747) (lf 1153049060304551992) (lf 1859747) (lf 1859747)) (lf 3227927)) (node (node (lf 52228882915351) (lf 139646433427484) (lf 52228882915351) (lf 52228882915351)) (node (lf 8486466157489704943750) (lf 124807321976894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1941675) (lf 3227993)) (node (node (lf 15637881001) (lf 11677630510) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967751) (lf 1153003977508569102) (lf 131405666967751) (lf 131405666967751)) (lf 141303419117745) (lf 98964972404764)))) (node (node (node (node (lf 1138821) (lf 10604306462) (lf 1138821) (lf 1138821)) (node (lf 103915728511147) (lf 95665565466670) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858317001) (lf 1153049057485979662) (lf 114912858317001) (lf 114912858317001)) (lf 2007219)) (node (node (lf 81000833945388945089052676) (lf 8926462036) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 131956697071716) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564262040) (lf 140748494979108) (lf 14564262040) (lf 14564262040)) (lf 115457101795695841518534718)) (node (node (lf 711652314142883974) (lf 102260219002908) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 139650796044446) (lf 140752723214348) (lf 139650796044446) (lf 139650796044446)) (node (lf 108203214782563847118798886) (lf 7969930296323065118788) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375405)) (node (node (lf 12013838499) (lf 7600977379558972555294) (lf 12013838499) (lf 12013838499)) (node (lf 15638143177) (lf 1044959922079203408) (lf 15638143177) (lf 15638143177)) (lf 16175177933) (lf 3309929))) (node (node (node (lf 1155205) (lf 1026916381478387758) (lf 1155205) (lf 1155205)) (node (lf 8707709976289488437388) (lf 1080962874132398132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728707) (lf 855787293226024980) (lf 1728707) (lf 1728707)) (lf 7852564565)) (node (node (lf 113810124955787) (lf 125352379449351) (lf 113810124955787) (lf 113810124955787)) (node (lf 9002857885867424759956) (lf 963872581281824826) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725718491165) (lf 140750106263600) (lf 68725718491165) (lf 68725718491165)) (lf 3416479)) (node (node (lf 12416393367) (lf 113257751363612) (lf 12416393367) (lf 12416393367)) (node (lf 46734412161093) (lf 15235252250) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755017) (lf 1153049061915164752) (lf 66527500755017) (lf 66527500755017)) (lf 3522881)) (node (node (lf 56628003266595) (lf 8486466131094915432478) (lf 56628003266595) (lf 56628003266595)) (node (lf 100344827939109294114947084) (lf 7231790286609372577804) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8523735119) (lf 3424627))) (node (node (node (lf 598033) (lf 13691297868) (lf 598033) (lf 598033)) (node (lf 105015105872015) (lf 125358016593996) (lf 105015105872015) (lf 105015105872015)) (node (lf 65427317923927) (lf 855766398881218582) (lf 65427317923927) (lf 65427317923927)) (lf 16577781975)) (node (node (lf 9731956877) (lf 918828887084204060) (lf 9731956877) (lf 9731956877)) (node (lf 11585104751532957909018) (lf 1135020364117213262) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510338129) (lf 972880885953790008) (lf 6510338129) (lf 6510338129)) (lf 3211535)) (node (node (lf 51129237020685) (lf 8053850140) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821732469624815622) (lf 1022438073504071728) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1080992018976014504) (lf 3457359)) (node (node (lf 3825606697) (lf 138550008840236) (lf 3825606697) (lf 3825606697)) (node (lf 8707854107422429315212) (lf 972880883000999948) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13577312605488510992432) (lf 3506557))) (node (node (node (lf 1006739467) (lf 17046741118) (lf 1006739467) (lf 1006739467)) (node (lf 132503030849709) (lf 983124) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108004270019068054) (lf 118753564753946) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 14020088513050675347548)) (node (node (lf 1220629) (lf 1026919677798285340) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 117655798022230) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 140750240579646) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162395)) (node (node (lf 12751986838) (lf 7895990176750040891422) (lf 12751986838) (lf 12751986838)) (node (lf 5973286983) (lf 114361826566224) (lf 5973286983) (lf 5973286983)) (lf 1859787) (lf 3318163)) (node (node (lf 3959808043) (lf 126455514972206) (lf 3959808043) (lf 3959808043)) (node (lf 936862535504150670) (lf 1153011674090078222) (lf 936862535504150670) (lf 936862535504150670)) (lf 9445818464107209818288) (lf 102263507337244)))) (node (node (node (node (lf 1204363) (lf 837764097616855084) (lf 1204363) (lf 1204363)) (node (lf 103915728511141) (lf 12080382004) (lf 103915728511141) (lf 103915728511141)) (node (lf 132505178595473) (lf 6789140490831622602772) (lf 132505178595473) (lf 132505178595473)) (lf 1859795)) (node (node (lf 774698310208405636) (lf 1026938369496236039) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716973740181) (lf 15436021862) (lf 101716973740181) (lf 101716973740181)) (node (lf 14765670602) (lf 1153040263003439142) (lf 14765670602) (lf 14765670602)) (lf 140754603131070)) (node (node (lf 1253401) (lf 1080966172666970140) (lf 1253401) (lf 1253401)) (node (lf 516153) (lf 1022418280415428628) (lf 516153) (lf 516153)) (node (lf 135805189808295) (lf 8560262135479863541828) (lf 135805189808295) (lf 135805189808295)) (lf 3440943)) (node (node (lf 1351717) (lf 9298077834343338311710) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 990910671921840216) (lf 13893214411) (lf 13893214411)) (lf 15906676909) (lf 3441003))) (node (node (node (lf 122887) (lf 12080685108) (lf 122887) (lf 122887)) (node (lf 26941189316623) (lf 12482936890) (lf 26941189316623) (lf 26941189316623)) (node (lf 51133264076869) (lf 8560262109091584475156) (lf 51133264076869) (lf 51133264076869)) (lf 16980549813)) (node (node (lf 7600770206283894702214) (lf 131949449314309) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1515577) (lf 927853681478058060) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 1153030368069730352) (lf 69825498701911) (lf 69825498701911)) (lf 3178761)) (node (node (lf 14564139161) (lf 6443139100) (lf 14564139161) (lf 14564139161)) (node (lf 97926681079912863791333380) (lf 103365099675684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 140751984640088) (lf 66527500738633) (lf 66527500738633)) (lf 3260741)) (node (node (lf 783718705347707014) (lf 8855473070163815612446) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121509793849485) (lf 103363488464908) (lf 121509793849485) (lf 121509793849485)) (lf 17114734831) (lf 3375481))) (node (node (node (lf 1187973) (lf 14362386518) (lf 1187973) (lf 1187973)) (node (lf 8781442908838841073806) (lf 139651667968076) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511432038939215151174) (lf 1153040261929697302) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 13872496543863466164280)) (node (node (lf 14026940557) (lf 94564442800156) (lf 14026940557) (lf 14026940557)) (node (lf 104466222637234) (lf 1144027563506270286) (lf 104466222637234) (lf 104466222637234)) (node (lf 12986944728738600517712) (lf 7969876246530466807864) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326223)) (node (node (lf 4228112411) (lf 1080989262411497500) (lf 4228112411) (lf 4228112411)) (node (lf 127008023060679) (lf 124807187726392) (lf 127008023060679) (lf 127008023060679)) (lf 909411) (lf 3375445)) (node (node (lf 11879653543) (lf 963864884700430380) (lf 11879653543) (lf 11879653543)) (node (lf 44535523106831) (lf 8117540246923703418892) (lf 44535523106831) (lf 44535523106831)) (lf 141303419363561) (lf 3408255))) (node (node (node (lf 1812062219) (lf 102263507845178) (lf 1812062219) (lf 1812062219)) (node (lf 1080961229026328720) (lf 125358687682646) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1777753) (lf 6789194542823244169252) (lf 1777753) (lf 1777753)) (lf 141304224522429)) (node (node (lf 83418980732527781374738436) (lf 13825064988) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243487) (lf 1080989262411497568) (lf 4228243487) (lf 4228243487)) (node (lf 134705812644037) (lf 140751448539216) (lf 134705812644037) (lf 134705812644037)) (lf 3211553)) (node (node (lf 794655) (lf 102265185058846) (lf 794655) (lf 794655)) (node (lf 7047028805) (lf 12617277534) (lf 7047028805) (lf 7047028805)) (lf 7584194661) (lf 3514795)) (node (node (lf 11611234443) (lf 9371783754641110941742) (lf 11611234443) (lf 11611234443)) (node (lf 1071970524325265550) (lf 1153022669206519822) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 958563) (lf 125353251864604))))))
set_option maxRecDepth 524288 in
private def p21389 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdbe026836e838b012c0e24d71897235c2052c0370149028601b80a0821300e4084410580720412060c0470181030e02380c28a5313ac2944d858072361208cc0490231046e024811a823b012408e40bd808e02f205fc047017d028e01b80a2814f00dc05341078072041a08bc049022d042e01c810a8a1313a4284450d89d21432293c4eb0a4d149627585248a4713ac291452189d614820d7c03b035d06ce01d81b2836300ec0d84347807a0d1a1a2c03d06890d2e01e834a869300f41a4434d807a0d326b2c6671ac9142e274850a8a1f13a42874e53808e394a71ec5991c79395e627816719a11ac63588014886b02f4044808b0af90cce1b584ed06661892219c433086a00aa72accdb064632da729c0db07da394a6bec3eb1af9394e04580be9ca30e842504e4f8b16068c1094e4d809a11d2725c39b08060fa2724c32319d9342e68583231a1b31940a48bca9a1730d40a38c6c980b17041cf83fa937b301468683df1a152346468817b02fe2562468c9bd030a2342723c5c1083217da722c5c1083e17da721cd4f0f011c9e0fb83070b7219c633386708d7b1af43934dab8c62161c6d8471b8f5a1c6a339c6670ce5358e0fb8d628fb716f42f946718ce236ac3ed47578f5a1d5a5dfc14702a22efa720c7d90d760c9271fc4650c4938ee0d18e3a85330a1c14c4e3d806e00ec13b81f9046138ee31c84e10b1609ac0f984f704261e143e287189c6b09ac71a4e2d80b638b404c4bbb806e00ec2f9857504612ede01c8037007a2eec2798bb69c7316f42914e379af61cca6bac4a51ae938d60f982408f0f1eb43c34e338b621452361c7bd0d86016a3acc75900b5386602d8e19034938c63c287c50fa538be09b80728dd71f2437547b58fa21ed43074e258316389437746e38f961b8a716ce210d81368e072810e8d9b368c3664e2b850e289a3dbc7c50f6e183a714c6d90edf1ef43b74e278dfa1b563e486d49c4b1ef43804e2385fa292a710c7cb0d99387e36687cb0dd9387619a84469c37016c0d38e198e0e1b02362c05b0d8a1dc23acc6c30f7a1d62384c7bd0e11385e06d80729aa335441924e1584ee170c1304e1383a20692708c5cb074a1a8c30d84988ceb163c33a476b8f8a1daa707c0e100e51cbe39c872e8f231eb43c84e0d84d6090a3edc7db0e4e1a4633486910c0e0b52705cd7b0f993826250861b0d45381e07084291c0b01c41414e038c9a16c43474e018aee187c24f4dff86a214526fec55103d60b426fdc09306760ee21fcc41907f137e61c880729bef16543564df58dfa1bde3e486f69a931b1402d42098af6081c1048d489be714742a946bd8d7a1c5a6f8c5970be137be0a482149bdb16ac34747a18f4215a26f5c5bf0d3937a632a869c9b9b188c14882930f9f373425046b78d6e1f3a6f3c4050bb13796101857c9bc7080c18685cd0d4618741714de1873e377e05d83fa9af30eac6bc8ddc8d2b19a434a4ddd84120b823bec5b70d291ae635c877c9ba30b8c311849a88c3120423044918b1e3744347448d891a01bc248427f861e1a8a13ec27f00d209f26edc6670ce911ee2b98d5c88eb11ec30d84749bb317042be4dd7874e0e8c015466f8cd219bc6d48dd58cd219342d886909ba713ac2e383650cae14a233cc6330cf137466d486749b9f078c0ee85088f371af43cd85689b9b0eac1d4802a9b970ba42d1822e9b9309c42eb4dc78f1e1f826e2c4ed09de00aa6e1c64f09921a3a6e0c7d50ea71eb43a94dbf8bae1f3c3e887a69b7b353c3d24d9b8b4a366a6ddc5ab1b7319a43484db789d218f42cd85089b6b13a42cf8d9a9b5336ac3ed46978cd207cc34b478f8f8a1e3a165c2cb0ad11a5e180826b0d2e36a41204db38b0236c633386709b5f10b422f468f8cd21a3a6d6c4010ba936ae3ee87cc8e431eb43904da98e421eb43f14da7837e17240e146c58f461b1215ec03b03ba064c0d842b38566185c15e4da58096077c12681be9b471f2c37f40ef8862126a076c0ef01da189216ec28b05b9368601c813b00e5367e28e838b1b250cc60268331073e0d9a6cec385070e0f426cdc1fd0af9364e0258d929b33012c0f080729b2f07e42d28d95874215f26c9c1c300520daa6c8c229013f00dc04f47078f961c1a6c7c1dd0096064c0e14d8d849a362e02581df03891d163e487449b13166c31e86869b0f0e54039455b8ab619dc3e686bd0e4e1ecc16a85650c1d156e2ad855d0c1e0b543db87c50e55361607581089b07019c2474d81885a120422f4d7f8b9e0ffa6bec3a906d135ee3ee8726884b1de426f4421884201ac2124d798c4612826bbc2070412351e6a384a09aeb120426f450789d2141a6b9c3a1093d35c62d083a10d1635be30a849e8e6f07d416c46bb8d761cda3bccd4f0ef135b62188d6b874a12626b4c3a50941359631a858f0ce10b5e2638669028212bc6b286bd0f9a19cc2fe86010d260b5c6b3c7df0e531f443944d658cd21c9c3ed82d70c0e1a4a6b1c28705a9358620184de9abf0e946aec4310941356e33485b903e61a443cec5690fbe0b2e3e8879c85930b2c03682c89ab318a42c686709aaf12143258d558c5e0b0c3304d5384d616e418083250d2235463998d4f8fba1f6a6a6c4310931352e25284469a93127c6a3c437087200aa1b7c33106dd1546033806d0505153e2a780710aa1) (ReplayFast.packedGroup 6 0x3c627aecd351c37174c6a24535806614d42968e1a9eb70b3c7acc32319ca135c7244f5780e201a42134f5589aa33aa7a9c1a70a5a06f27a8c0eb020936fe2c08dbe9e9f334426b8cc29e9b0de43614f4b841a06240c281871a6a3284207841100861ecc684822317c93d2607084271e8f01c41404f458b023d0e31a8db09e8315b42bd822e9e7f168c31f868a877b0ef41e5857c9e7b074c0198041024a352279dc70d03753ce607280fe8a0314040d84f3788d2124a79ac1dd037d3cce28185569e6303f400580949e5f11ac08d4f2d88a2123a795c3c106893ca638586e69e4f01dc05780971e4b388436b4f2381fa3b4c0874f2186560d1278fc6d91e3b1bbc0864f1b81d2051408786ef0df13c6603c8095028a1bdc36547358106035c05f46919a9e35ec34847338e6a1ccc3948d4f0d213c5e3358f150f3e1cb43f186909e2b180c3058f139b723c466b382d49e1f021406f80a09e1b07940d84dbf9b7e19da785c633094e19ca784c16302463bd407486d90dde043a783c18f035206f427885110aa537e601e8df89e0b140c1a64f03862a02ec18b4f018f0a197a580cb0109022bc267dcd0309ae33ea77fc5591b713bf63258a869df7181c16a4ef981d2043277bc13b054a0b4277ac07f015d3bce09d82ba9de313a427683d3070a0d225c7cb8f169a144c5d14eef888203fa360c70b0d813bb609b82ce9dd7163c3198db09dd319346ea8dc70f153b9e0fb82429dcb01bc16747bd870a1ef2771c7850fc13b8612780d904f53b760fe82e505160b82748c28b05c23a4416f4ec183fa3b747604edf827a042a76ec61705c13b6e6d48dda8f8b0e6c3e24ed99b5219ca76bc42d08913b5607e8ed38dc61bb2768c5c70af93b3e06b80a69d9b03ec14d4ecb8c5219ca764c5891d651b4636886e49d8f019c1404ec584060b8a761c6470d253b062d182e90d0d3afe2c68dda9d7b019c0824ebb8b8e195c1b285208c73068c31c84f69d7316e434a4eb78c7e1a1a75ac1f90af93ace19d84f89d6306b415d4eaf9bae15f272fc6411cbd3ab633b8da90d253aae32b86249d1b171c7464ea9826a045a753c1ad0a111f162dd87c49d4b16ec3cd40ab815616ec1214ea38d861b62750c07100da125a230c42d08c13a7e0f081c49d3b019c2144e8b8caa1a8a265c4cb1d153a6e1d2849c9d3306b42cf850e9d2f019c24b4e95885a111a16bc30905ad3a4e14586249d23080c18d47598eb21052747c5870c6219da044c089018539fe3238e7e9d1b0d941fa498f931e05fc5464e8b86061df2744c32f06893a1e32985c50d393a162c78db09cff0c0c34947638676162431b842d088e1d8c3af87870eb613d422f8dcf8a560d3c29045278a42149c2b585c91b9e39fc0df4e838a5611fc32e4e819b5236c23b2c7650fad39fe0c985089cfb0cac1b34e7b8b12120431b842d094a0cec22383b50ea61d8a058c2050162098273cc1e3037d39de2b984a09ceb0cf4398805a9ce71eac32e8e718ece1efa72dc59b1cb539be35b87c09cdb04fc24a4e6b827e125a734c62b0a5e197a733c1ef0aa9399630d84a09cc739246684e618a5e1f462c487d09cbf06b415a4d4b8676120421686371a95397635986d69cb718f42834e338b9a37a2716c4f51c27111c3b287889bff163433b4da38b4212e43424d6383ee19dc70582d89aa7172c6f4447b8caa11ec34e47dd8c5a121c32e47d1867613d23e5c4850cb91f260f685548f8b07cc3cf43f78ae60fda3e1cc9f0a2634923dec32b06d51eee2e5869c8f73120c32e47b3805e38b2248c6670921156e333855a886b011c21a47ad8cd2354a3d5c6511bfd1a5e2dc86968f4719ac6b147a18082368a3c5c4e31c651cde33587368f0700cc70946758cce19d216cc66b05b113d627084f481fb00c407e451589c614520d3c033034d06a601981a8834b00cc0d2433f806a0cfa19ec03506790d0601a8340812b00bc04a4097805e025a04cc02f0131043e020810e82230104088410d80820432080c031020102b601f80ac815f00fc05741bb808606ea0dec043037906e602181b8820700c408140ff806203fa1aac04506a90d5e022835686a701141a9435b808a0d6a1acc04506b11a4e33486928a2f138c28b477f8fa21e0a363c7dd0d8d1d9e3ee878a8eb71f743b3473f8f461cfa388c7a30e211b463d186d08db71e8c36d474b8f461d6a3a4c7a30e951c3e3de870e8ddf1ef437747398f7a1d2238ec7390e391d963bf87648eab1dfc3aa479f8f5a1e823ccc7ad0f551e163e287c28e4b1f1439247618f8a1d823a1c7c50f091cc639887428f2f1cc43cc47738e621dca3aec7310eb91d3e398874e8eef1ddc3cb47138eee1c4a385c7770e151ace3e586b28e7b1f2c39e46b18f921ac2386c7c90e19183e3dd860e8d931ee430746c78f66183a2b4c79f0ad1016e364805a8d831b1c02d46bf8d82016a35ac6bf00b5005635a80148d671acc00a4e598676162431b83b9011e08d40cf84f88efb19a43be42d58cd60b5233bc6670ced35663338d5889ef138427b44f989c213e26bec04d1af938e62758e38980b10646024e478b2e391a70ac1f91c29369e0258da69b9f13a46e74dcb83fa372a6e1c5b71b85367e0f18d9e837f012c0df41c1809607020e1c04b03850dae026836a86d301341b44367809a0d9a1b6c04d06d9)) (q (ReplayFast.packedGroup 6 0x4dc5ff865b1132228c24088ac8553066c01380eb17d2214432083491812110c44c88930cb613cc5ff82a917ed21460cd804317f20b345ff865b11322144221829718122fdc2828348963b011460581390a3f0e24249419b80862fe40228c0b163a066c09c846b0712046c01380f30a3e0daa447c3a507f5066e608804518162c747b4819b111e301e23784710c49066e0218bf91ee2066c6038eed17fd301e191831f17f636946034f7183be07847b7cbfb06462ffa44ec6ff0dc603f2447cc11113a223c24188ac9edb03ac09a811a9ed3135460a4f61832606ba7aec0dd013d39e62948e790a41293628781e90a0d179e3158a4c8bc7179c2f1857c82f3012402381789eb337347ac4f5b9aee0b827acc2e31aef15ec6bb4f55873e10647464f4b8d4a350a79dc139092d17ee18f86608bf317ec2b585f88f57138c3d54f018cee3b46737865c9ce716b427185331ce53a067408db89d4f0d9432b84729d3f0e6c1f34e719aba15ec1714e6d9d021a3a733c53b0cb9392625c868a9c6f0e846ae4dc9936e19726c9c65d1ce214526c6cdb90ac60b5221ec7250f0a1edc14d843d0cc1362e3c287a885330b0c14c4d458b0a37226a1c5bf1bd1350632d84469a4b3b8c6dc478987721d543c44d2187220d32650c2fd03ea3c4a64fc3511b8613243f1875707cd327671b8324992f07d416a48d383ea234a62fc61d0569266e4cd87e298070e8424e4be5827604123bfc77f0f4d2eae78087e0949b14ec27a49b78efe1f023d8c71d0f61268e2578dda93371e642eb48c58b3e3a9a33cc4a70cf10cc61b5836706623b423e1c11b01e703cc07886248f07020c06b809f01421cd405e8715873e173c7b0470986a61b7e3a786de8e0b144c0dd42cd826e078416646f58a2606ec1ac874f0e2913ee01780d10d690f0e27d83c3068d14f60a880fe8a6b039c0a380fe87fb190428743f78e9e1bd2151c3f707f909362e286a2838b0c0417c8a4c813302640e2806f00e2093466882cf1c9109d626e8d3e849b0714038806f00d602640bf847b0ba20a0414185cd1eca0b3c3508ced049a32840e6898713223d2c24283931a7d071604c847b1d0e174413a8d3509ba34fc0e284951a8a3d740368067027e3344140828319da17340ed86a1049a3d2a13ac099031206140c38bab08f63a1c2e8827519a22f8c07087c9075a109c6a285cb073e1a846c68ca10a6a01b40f28495192e34fc26c83831a860f1c151857d041a092413e42a3839e010c5d585d1054608e43d98c0317c914d61408f6105050a8e0218033031e14d40dd870d0e0a1ad429e81a684eb02640c4818708f63a1c2e8826f04e609c47248e671a12351416482950546325c0198275194207846c981c31a4e063402283790d821e0a13ac043031e1e0c29a824f9e761c120e2cd8b0aa9026623d8099049e135c26a87c309a20c8c0c2818702fe09c413a82731d0e17443848427085207142e587bb073e3d9430c8f6111891f0e7ac8e6d1a5d071638485d10852071403684951eaa3a7c73387c2838b17440e28555091a1f0e1d68d41193e34f402183c907822f84690837f0f651c260348067092a0b3c7aa424f813201bc0388f5b00e201bc04c8393059e0c8c7aa409988f6174404c84bd0816131412789a31eca261a127c09907b211ec74385d106da093c21380e101b632fc1f28bfa849f026420583d908f617446618d23030a062426a84d107ca303406c824f01820a0413e8f6900ea071c0f681e503be08345ee80951a6e324464e87090d9d026623d85d101320eb420787c31346266c66184d51a5e2f6424a499b97c6266a4d1c06b00e20a0466184d50726332a3e1c099081e11ec7b28f6d00de04744d18393072a0e1c3e184d519951f0e2e686a11eca3a1c12684d51a82317c692817f0f8626da4d1c17f09aa268c6974f6d8132103c1d6847b0ba2266c5f184d5091a34ba5f1c0e10851266e66184d50852360c665409988f6174404c817f09ae13542688f690b9a1a74350861913363dbc24a80671eda019c124855104462f8c67f4f6f999634bc06e824917c5266e2e6869d0c321a847b28e871346332c697824d04920ef41ca838713361f0c6a049a39eca01bc08e85cd07260e246618d2318b6093c22e83fd13453da67b48f6f00d601c41c9828119853dbe24a806d00ce0a047b6cccf19863dae1e484289ed3332c6978ba718053d4e06f84269d8f01c46c5c06d092932564c0839f130526de22e89b69807037413e82811e92086403885cb17c70ef42144099831202647b44bd980da3b1a008c10d002206e204cc09908f617440bf818509ae13542688bd91e4e2c746068c11182632546014bd9962e2f745f08be317b2325607083930852109c1dd83c70b9615f424a82170aa102662e8824f04fa026458b84d717b22f7411282171e920fb42e5857c8133061404c47098e121c3c0c78f52813303642e8824f050201c423d8e87030e135c26a80991929093e2e6824f0d4132563e4842706da34bc69b8d23092a01141bc813f0aa2339410681db0f65026601780d91d0e17442e586a1049e362c13e8281041a01c403681c703da079404c8495192a1b3c64f8d41031e1c2402181a70a7a1b0a7b4c47b09aa12346654f67839e1eca7b2c5cd06221a827b1c4bd1a7d3d862d28eb49ebf1cc43744f1981ce) (q (ReplayFast.packedGroup 6 0x22640948539100a13742438b0f1696202c7b3480589d62e3c5a68b11100a3d9a400c4e909da0d2a298c8ad1706214444c80310252040c37286e30a6214e606680d5161d14c627484eb0a622584400895d0a723522298c8ef12ce202c2988d4891df14bc2a088050d7d2146428895691db23b45938b87161e2d2c094837f019a010c0e786c30d7e1b3c3718f3091db00c401a8b24915b2c340a88b229147168c0a98579114622b411782a7030122b6451813b03d60b3a454cb9709ba2e8a453c0830181228e0a98b8308ee226e5918147166d226659484dd164d1cfe09f8389092d1ba6034806705a11b36037807105a111de27484eb08ed14de578852d15e511de589895f0a6614ec4ae4279818a35220dbc6cd0315060e161890c82a70bac1648152830313a4277873e82a72cc40a9847710a2060c0c0889b05d613ac44c867f11f21ba476f821f036e28d41618b0902a22c7a0dbc4e909d613bc106852f0a6e14e44518a331152229c35f827904ee0b0c38381c114262cf40d381b7168d214627484eb12a614bc4a84477913611dc0a98b3105d6168c58a88ad11da2da41618bad11ea19fc42848ed83d63bdc1688b2b00de04fc0a88ba316722e2c45bc443127d22b62bc84e909de08c439f88ac913711dc0a98b3105d6088c164889a914714bc2998afe8e4735ec391489b89d61ba4456867f113622dc29788a312a522de2748a3312a20b0c476447782a62cc417482eb0ae215dc27484eb0b46153c23b855300de0e541c882d1116e19fc2fb822307a624744778a2a923b2e6c5c683b3162d22de27584e90a9e14ac30986850bd61a9445b447789d613a42a786130b4611dc34286a5123911de27584e908ed24760f681ef166214ac0a982e905d622de45b88a39136228c476c14b166522de27484eb12a6254447a895b1232192431582fd05862eac6ea44778a9e19fc5ac415389d213ac4768153072622dc23b491b8246043a23bc8ed02a60e4c59882eb09d213bc2d184971dbe01b409f81b11c0219fc5d6857109d2246c2f9822316d62cb45a28b57162e0a5c0a888f682a723b459882eb09d213bc0a9806f00e20e541c682d103622474085867f12ca28bc32d896882a723b459884e909d6054c23b88b78a9e17a45ac855288ef121c5d1891b08ee17bc5d344778ae2168c45b85f282a70bac598847702a62b9c517865b05d615c42d1891b04f217cc33f82c912d128be517867f17592b9e47684e909d62b9a0a9c8ed166213a4275815317462b9e2a785e916b1054e175806d02162ca42b884e909d6168c295891b04f217cc33f8ba102a6250c297894088ef13b4274834909d613bc0d8855308ee2e245a18ba309e606144a0447789d613a42a9848515d219fc48e82d1026e11dc5738bac95d3121427584e90aa628bc32d896915ce0b4409b847695cf13a42758ae90a5e2b9a517c4d9175125a626c8b6692cb25945d144778c32187c23b496589d22e245a18b6516522e842798297088a28ba48ecbad11f32e9c32d8b6a91df0b0c5b548ed9662168c5ad88ed11de13ac274854f12362eb2477c57109d213ac2f885f704f20e5c2a948ed96b62cc417482eb0ae213a427585a30cfe2d545c9891b0d4a17d413b826704462264476896911f2247447782fd0b720b0c0fb87330649246e5ca818512bd23b6297864911ee258c48d88ed0b620bf46dc8d670f45257e27484eb12ca14bc4af4b9589d213ac299853b030a25725c9cba909b62e5a05ac0b507f52d5627484eb0a9e17ac1cb855303de2d545b384db16c12d565c9832316a92e4e26d889a96b72d6c33f8b9309ba136c5d04b93972a13645c94be98b120cec7164b3989d213b41a447f18fde1fc40394b319c0219fc54784e90b462cc44b08b3909d213ac5ab8b590aa60e5c1ca8b5b974e13745cd4b5984f207bc3744b578ae213a427685f10be62eb410f8b4509e62e341e08b3b871a0d1a59cc4e909d6153c5898bac966306145474b1d84f207bc2f94b1389d213ac4b0896b0a5a259a583c13b021523161c680df078a10a245bc67f1c0122b65b4832316b1228e0a583231661226e5b3832316ad226644c8b1302922ce244cc15502962c1a428cba902962cea423c0df1ed51dce06f84228e7f079c0d846e996d60c8c5ad46c584ee17ca28fc5770c3e128227fc3971e750d7e3528dea859b038421342b18c7a1a2a154c5ab0c8e36e20cdc64111890026020800917dd0406362848880a304e4797404f827211ac28f40098336011460582a908d630441af82b117d20024604832b09a6190427f8851182d00261588be9008a302c154846b18223054228819b00862fe42218009108e135444c84f1057a2fdc14b82cd17fd002622184510012001c0278051052a18fc080889b0dca1ba439f8773067a12241d684ab0976304a158c35f008a302c154846b1822066c0218bf91b0a0ac4155864117ee2ffc2698c091146305c0f18df29147196c27988b689a70cac1a4435f808a302c154846b18223054228819b00862fe41af838b070e0e146c78c17181a30245fb84d309e622642218be91b0a190445448998012013c02884890682224e39f87708553010c5fc80451816367c60b8b1d18220aa40378071070a046c60480eb17d2110c44c865b059e2ffa154cb1d18220114605804317f2367c60b82a90236) (ReplayFast.packedGroup 6 0x317a16ec20305b939a6137899a9c8314ec13144f78b0e18c427b4e2d8b1637ba3e7c623051e1f3a6f7c26b1bdd098e2d782629b370e846cd42b38076018c01c8061059e0aca4cdc5ab0afe0aa429d899a8e47068c64b87230531386613581f31c9d37ce0fc85990af927662c4858b13b11c7638e87d88f473d0c70587a2992f0a1c64b45798a7615e25b3c1c91e0d1e76334879c867b0df419e433782520cda155c3730555041e09d8106866701341994b5b8c662d9a131c58116b505b60b68262962f03a458b4b3981d22ce26d2c0eb1d51327e2db8c9e9b3f0e34790455f8abe3c52081c12b02052576095895c95e3032c5784af381962bca1aac37f06a9257e093895e96af0ea45ab4b1d8b322c7229ec1290a79361e0628f268e0b073c3824d83872e3cda6bec6491cd10da61c58368836307a40d843c3872a0f0a5bdc38b16f514060f48500853b079c14e495383d2254a57dc39115f52cb60f18b2c8bcf15fc2f348a9829222a23d5c5b30f55359e1748ec08f4304843d0478b8c9a1e2a574c08315d1002601f800889a70e1426948a781ae229a126c6530499305e3208e9898270e1473e4c11870e35f2606c5cf017609923cec4e30f3a3752604c26f17552fe61378e411e892dce1478b72853318bc14c4bf78d4a36225d5c2f9193a28ba5d4c61106bd2e9e1758eb697472c9c290455d8ab215747894b9b872e125a5cbc3a11a992e562e48524972707b42ab4851827621425c7c0df014d2e3639e879490a3214407643698a3a0da25c5c3911e0906c628181b0829f039c096814f1ddd04ce09986c2971316642fa4b878aea15ec1ff40038002000c0a24103852e040a5c1c0db018122b60f688ac96f714641f783689663037c5984b73851a00aa5b7c1931e692266195889896d7036c2114b698b820e7c2cb857c91270a1c517872305350cf6449833c8497165c1cf8c050496036421a4b6789623a525b2c39b07692d8624384a70cc218142234b5b84de175a577c38706d118662e6869d0c3215f2131caef01d23c7a12dc2630aea096a121c5af04850ac62cd82b096b31f9c34a4b57886e127a5aac651090639ca562cac5127e12c44924ac5896e12d45624b4d8b7a14825a5c1a319012d1e0a286f70dc108860728220968b048479c4aff8b26142237ac0bf017a0f6411c86f484370d9c57f836a834f086c2be40138026069a5a1c32916352d061ee8b1a967b0ef405041b7836e025a578c07f15e12ce60a48079005e0354091815b00821ad437b8144966f0e1c1f8836696671d3c02d4b31878a028211bcd490e06062a0e0c0df038108b6116856f046d0cde03b815100ae38843718097066e14f2449c89309112cb628e81c2913b22740c54b2b829a2c8a594c39709252c9e195838506892c961e28422964701e404b4b1f8caa28d258dc37506a52c5e091815b1c4a043a45bc1ef00e5088609088b704412c5603b80c5015d04662c985f281e703cc08c4b1387120d9a588c08301ae0282587c0eb00a12c361c98494961301147a640ed81da0412580c37507ba104a155c045065239d214ec29d0361041e083829f0556189257fc5c70a4514d60948534810b0214043857c95f7140c1a34af387c205a405741dd83ba3d82578c3df015d028e03480710146008c1a24aef82da3bd21aac3290a260d52574c0d7013d2b9e1f683f30af928d62e586a2945f0be43d14a138c5236c24b4c2fd03ea1a424b2c2eb1e7d094e197834a8497092c129857c92bf116c087495d81ce0a5c07e495387223cca48ec713037923e609e810491df01ac6c148ed8392063c0d448b79da603fa456c0e11b0d226e01a837d1a9122661c68f2a90a30aac5834235845e08d406e80a09017031c78448058e8a0d522bcc53315dd13be090822181ca04320c0c393092d054e0a981810442202a276c0d7010602f2110c4ef0c42054c27684e90c2620141a48899030215dc11082b50af2226c5af8edf17062d045b98b7b09e6196c6ae8b0115f515e60a98181116d13be40288990302168c30981530d0e15e43108235046613bc15b88ed115a200442848ed966e052458648a3807600dc11a485196d22d9423b88510bde13745b048058302054c5af880502a6228c44d806f0302184c3108b3702922c3411082b50215228e0a98181114622de5af88ad8c4215e40a982e11132168c3098687170611dc3528277063e0c545b748a9819a01e404a48a382a6060440548998302168c30981530d0e13a4275854f0bd6202e5af880586462d42277c4e909de3c32400c13d092d14e609a8f508a630c443514181830213ac27481ef1dca154a0e0c3c9014106060e085a30c26054c343868b114615c43108531030217d40f5822105923bcc1674187831e38620c0c5790bde0f241178181054e0a5444d80df0142020c4288187031205fc5918b51166e2c6c01881d901ce00fc07e86e10dca1b546a48ef506e20f643b9453182a62e0a0e0c5a30c26054c3438579114613ac277820d046a08cc0f38181054e17bc13b8295038214c4167811f027e22b429c8b2b17162e8c45488b68a7323b442880d5070213745c48b4d1622010c0e783b30f6514c627785a302a615e411a81e709d6184c34388a3046609dc0e08181052a17bc153857709d213b41068801075a3bc41a48371071e22b42988b8310a2)))) (q (q (ReplayFast.packedGroup 6 0x3d0c5fc83030602262473e89f297f310dc7b38f430c8e18b45fc8a911cca2a325fcc90507423d0c32384370c5a165c54884b50b1e2fe433785b9151627cc2758db493bf168431f82e71c9110de5218f4305fa0e84131886110ca24147668a910b4212e44ef89650d5a273c0fa8d4d091a29f4241843705b21cbc3f38dc31cea299221bce77062a170c21b4ecd85fa191c3168d8d0f9a353c6dc82a902f616e42db8a8d131227cc7668a648c1f19a43074f4384c62a4a700c5b91b7110de7008437093d3b3620c8dde9cef052c6874e658b562fe2704c5ab0b023a026f9c53b0bce10fc32e4d8d896a19ca613c5c31b2d157e33f8c26887b0bf4323866905860a1c2af843d0acb1cac2b2460f8abe183c3db872f0acb1f846c6455f8aca157a6f2c5b906023b646dc4db58b8637925fcc58f1d0128462e18df292330e3c24b424b8496391a131c9190742098c71b8a1514212ade53e8a318cd63e04164862d085a120c3258e7716c61f043da8287143d28462468f8105921abc6758a07890629f2131c2630c32290c1458f9c8c3324140bd898884c70e845188ab713be18646ae8a0705ee2a441318904940f1a8450885cb140d098e13189f294231234689848314212d5632a869e8c330e842e68de916aa16940fc861896ab123416982f314fa120c6834af980d63d1a508caf91296098c5084af58b9a365a55bc3a112321abc50ac4b90939281e17c8a11140e2d541268a14946324645464a2985862fe24efc63f1b451c8e5188af50e46277a48cc5bf1232399434e409b8832026a48cc6a5152216fc31683a11f3236d471b8ecd123212d433987d30f0a2adc514827f061e18747044ecd8c5a241425a86730fa61c943c28ecd14623e0473b4db59f320e842df8e371e8605ec48cc8f5129624641618e770f821adc6b28dab11be36d44a84f4382f618b447a894b058610b43258e771e861f027cccf991f36290c14589891f3b0c3c7044f9b8c5a16fc71b8f99120a12d433987cd1af61f4c3b089891cca1a8c1888a7d085a120c22489f3028e3cda732c3a11cc93e660bd89049ecf3b744e74e75883239d27a1c7290cd60a1c17d8f790f692ade4be8f67136928a655b8f67145110de21b84391e8615f26f0c5bf083237827cbc419073e0f4a170c2e903fa30ac1704f5181ca04847a84e5f862228d2428ceb110a2397a7cac26b17553e4e2e285209d6b168c0a98eb49de309bc7784f91871e0d327c7c6550a61362e2d485330c92362a7c6c59b0a1d3e1e1378f869f171294243862d1e6614ec70987870c0a1f1c32e4f89858630227c3c5af0bb13e1601e803b0a1d3e0e32a84729c2718b419d8e131e653e061618a1e8a6317342984e1d8c5a1d843c286650cc214ac3028e1d0a0d3dfe3668e6a913b051c44e4f318b1e3a1413581f31e621f526a0c7d10676350275bceb7088d02762e1831a81370e7c2e0859707ea301426983d30136027405e4433809a10cc60380f49efb0214052409183e602426f7c1f31bdd3dee3e785778aee18923e7c28d0f9d3de62b2860b05a9115e22b87b69eef13cc19f4f7587021b0a7b9c33b16c93dc62e783fa9d6f14ac19a850691370e6c3cf40918c6619cc3ec86bb0fa61d843ea871b04d60c9410a82c5058e06dc048889a9d473bd40978ea28877197421d85e69ac707d4138873702923ada131c4b50c6616046d887d90d761f346bd87d30ec21f543cc8d6303ee09bc13182d5064a196c306814708913dae025804d0a513da62bd82308e2306e438886f09dcf09bc2d78f3702ba3b9a782c5a91e09226e0c5889d0e06112444d844c9ecf0b0c73b40ab85fe02aa28bc5a90a66192428b4f618b9a3a2a0dbc079019a05240db4f519daa043244ec0e7025222727a6c031006a1132751c3811d453d0e102820100553cfe2028b649e730e946ef4f3785f207dc16c4ecd85863b323dcc62d0f71362e6c58d449cef18b473b4f358b9e0e942be4ecd850e3b32799c33b0bcd1ee632587b89e631c6c10a4f2f8afe14ec2ea4c9d993a325a11ac1ad1e2a008c11a4cab85f232aa795c43d0e553c9e0fb826f193a0b5200ac70b002930c62e286530a4530be0f8879e887b18b421e4c2d985e30b46184f21865e3c52196c4e90b3e305c1968f149e3f00ec01b822c803b305c78a803d003a008c01483a91a8d3c5660b819b07220d12758c6411d611dfe19d877e9b2b165c6ca4f0d964e142a784c0930b220852783c59307f9337e2c8879e985f30c4220844519bd30b6616843f185d379e2d68de69e0b14cc2eb4ea99d522a9a77bcd771ded3b162bd82e099470b0c6514e0985c615d42bd8e08861b0c347624ef79b9a0b82615c29302120b24615477f8afe14ec2f3877f0bad0cb6196857c9de70374053456b8ad615cc1e8434b865a0d2a778c5af0bad3bbe19683448ebb0e642be441380b61d742094ee58a1214341c2832b0b3a0d1273bc64b09061982670c61d0c4639dc35147678ece1e92618cce71862110c670438b87162932769c0e1050537466e8857b0939293652685550a0d3b062418ce69d6f161410a4ea98586289a6c5cd8b0cb93a6616782b896ab18b45aa4aeb8c8e193c5754e958b2e17041cf8c0507ea2ba426983d29bbf173c6ef4e7d84060c2c1714e75873e165c6028ae907a939ce3cd87a48bef16642fb4c5f8c22) (q (ReplayFast.packedGroup 6 0x42c3e9419b8a762bf2085c64b090610b43b5878508be373c3dc40918216066c04882351f0208bc48280fb05c108d623d810b1f020b2413184bb17ed066e521819b091a042c55b419b8336290a119c4b11bfd066e0cd822f087a2a4a117c10b143d066e32a819b06be08bc345868d02163e04218862d061a08d407d889313e5066e117868b021618b4515819b152216343d189f2833728e4258819a845f19540858f81059202441318f8f1c6607e411785a302a60d7c79a8a2b0cfa108466c8cd5131e319c2028161134908be0488e331f1e19540858f810592098c35782f104ee16640fc85cd16be08cc1178f350e6a097c6c78193057a141c2808f9317120e1c3b9430d84c6042c565809102a627a451b85af1e4e09bc142877f0c4a18f4519423591ea10dc7c488ea833719ac4f48a3903ee37fc2c687cd1af63de46ae8d5f07323a94516410b81223b74521810b1486127c31f809105d6168c34386a5046a2594251826303360be452a8a7d151a27cc21684830b9a07e4709832d1511066e33582350c32127c31f809105d6168c34386a5091a2594251815304c618b452a8a7d151a10b4241864b0b06384c5bc8cf315121a64188819b10a227cc29582851de21e643644235948612cc085c49f0c7e024417585a30d0e1ab4131862d061a18fc17585a30d0e25942518a55046a2a2419d808f062a042c67842359526305c0cd8f15035a08d4593852b0bbe17a42f58547075207e41fa822d14ca2a2c18a8b11137a3ba41f28c008d170bdc17c8f6113e512ce2188091093e054c31f86550c4a218443287ce893f11ec1318b55097602445ab8f1514fa10b4241882688f7098c391430d85fa2a4a085c34b04a61282048c9cf012211ec1868f810592237a048c905061a3e04164809105ea098c33f8a2b012612cc5e880a7014a019c011810b16a111ee24f890508f60c347c082c901220bb4131868b1aba0eac0528bd30126220c4428ad113b6373473e468b94aa024c0bd8bd312fa029c07d8067021630d224fc431061a3e04164809105ea098c33f890514aa024c259849f17a111ee048830d05ea0b247c0847b0d16237e5fc8a7c8d17024418682ed05ea19fc345830d05923e04482809105ea19fc2468a2b096626d4673447b88f619f633f80ee893f0294043849e886f256c7a58954861b0244131867d05ce12ec186868d0d522564246843714fa120c69e8ac509662b3a186c263012219f417384bb05160c344f188df0d170c3c6e8430d84c618b45498a55061a1a2a4acc263012219f41738723897603ba33ec09105e6256433e87230d0619fc4828a43139e0bf4246826303ea29545038591012630bc2f88be1014e3bcc5468e4514c91c8e52189cf05fa098c0fa8a550b2217c474d8a648cfb186404882f30cfa19fc4e78905091a098c5498a5514fa3d94049848313e62f841358ef3199519f604882f304c629544828a4314fa273c24684b3090634f404980910cfa12341318a9314fa1c8c2418ba11a1e2f7c34d8f7c92b3024417980ef0cfe290c13189591312273a617c1f50b5609c44b487171e11256623d8a92929719543124437891a12ec4ac894b158a10da4b9c67f17c1237e46f817b12e530ae16186470f59300e0fa85910be12fde2468a7d16aa3b025e6c03d007230b25a8c06b00ce0d1424b8c2c904f098c3168a5515120cec2238a910ec21f4c6ff46a3871a0fd234fc69f19f21a8a048cbcd091a02441648f81140e335a048cbcd0122098c14582b31bba02945a888271eb52d461318905091a29545a88a7c979b300c7c082c90122098c5fb8c671af230ac482814d014a2f32601c09105162fde7628d5c81571c840554b55958a2b3c2598958936b120c0bd89b496a3024c2418bd6812302445214a318862223e7bd8d5c8123273c04882fd0d1a07d41318a3114aa16442f8848d140e341c67986ad062a170c4828a6501263c0c5eb8b8f111d28c604882631313295417e81f50b2217c46af8a648be316dc1cd8f168123024454985f114861c8e17b862d05f60be44c489cf13e63e3c7b28a7d049a1a942418a8b1b162a322f8ca43139e17c4680827d151a27cc138886110ca300c5a88a1f0e4629f4246848319611c8e31f84310caa1f3c31245f18b7e098c52a86a517ee17c46f48295091a28c439145f18b7e1a942f8486385863272048ca2b01220bdc4318a931d1633e45aa4863891a098c5488a7d096230ba048ca2b1a42290c04886a9062a33da048c9f31522163404887a3143d024614a81f70c5a12c42c68dff0faa1f343ec871b0e4235ec35d8f3705aa218c4e78def0c1a09ac048821301560c940ac819f14ca0afc1898c5f146934865498d018b9a340418886189a033a2c2468a0719e533e62df86ae985f120c25d8d009457098c52a4a01860238024edc64713b628ac50082c30f591a2e54889f3120a024c79845078b7a141a344c6891bee1a2a5d1c7530f0e13842c48c2f1cb117c66c485950be21a1c67c863f067628ca283c5471746141a3c4c0bb04b5023e2c4833b0b2a170c13b8eb503f20e647a08233033e023c3c48eb298070b0c7ca4acb94562b2c7c48a008be334841a6838d0be110de2418d3c84c7098c25c8c0284c70e8421b82c91f02098c3548bf91aba29f25fcc4510906277e2468cea886f10dc4ef84370516) (ReplayFast.packedGroup 6 0x226e3858a49065a26d42c384a71d1e1f543a98b8901f216fc308889b04fe05fc4ce489b8c2a3942385c0f90b7e18445768ab504fe05fc4d9457982fe2b7204dc09b093d13be1d284bb1422127a0d2c4a5085a0692264c7130e162d9a203c4ef01ca3b52157cc0511110696240844681f329dc07c8615032335a453540f9952e15e426184c915ee35741d08a5b074219041a583990ada15e42db832d136a161c346866909c218fc14a84b1067608cc44f87d5117e23043c38753113618e462f8b65077225ac0ea83810322101c04989e5034a2e8c38382af0d7e1a9c07c8c3a952f26d41968aa30afe2a5c33c8e8f096a255a54bc579154616ac3e68d4f0d1e193c5428579154616ac3e68d4f0d2a0bdc2bc86171ce20bf452443098612264244fc57f09620cec44f8232936b18fc553469d8d5e1a7244fcdc11e7d222625d8d6a910b12c431c8e310ced1e5e2408cca8af315e455446e18d6e36aa2bcc63f0d5e2a8c04c8a8e865b19041968a988a23170c6ca432d8c8229cc2bc86410dc202442538487065a160433c87cd0fae353c35c8d6f136a2e5c53f432d8af20244785832d0a211a7e323831f0d2514465828884865b189c37086470af2024424387d30f0a19843ee81db094e1d843a187d70d721f346a7869f0c822a5c2de85110c220cb434784df021604bc2db80d50702150c3cb805b1112357c44f4b058af21b8404885b90c8e379c18086e084c7189c30a8262953b370c264810b0fc11b86370809094af160433c46e18c821b846e84a459d7617a4746498b8c2a35a2370c69f1316093417b861506221b846b48579094e189c32086730fa61a7c4c585c50c22295c5338a7f097a042a370c6e10c82291252bc66714ce27d433981f70b761f543e68d7b1ef2226c71b8a568e473aec753872313791b8634f898b0b8a184413f86411ba11a7e04886e10d3e262e3208a9c8d3f19042bc869f0dc2262c2da83010c92379c2bc498b894e189c58286471bc91d0e0188035089d1b8604884870af2129c34f82950c4e1d0c17c81f71e161f4c3e687610f0a35ec16a82d90c1a181c1448f4d0892111c3ee866106fe0b1416386e08e8702440bf87430c7e1abc3208a450b7e1904308827f13151b860c4818502fe03f437086e50dee352400281448e871a7c30886410af22a542da86271bd62a5c13785810a6636fc25887428d3f1a7c04848858c8227d234fc69f030a23a234fc69f110a37726f7c2fd1bcf36e46d48f0a910b189c2bc84a7090e22143248641153a16c41968ed90d1d0cb626184c7097e190431f898b152e299c53f8d6d01760cb26eec64115291a7e320863f0c2227d434f83111ba305fc4c54b979abe299a442c6490b0214cc78045798c7e190454d45378af214da3a1c4a30a6619242d485d70f521d0c3c288850f72295c5cb8a7e9b9f100c1cd8e7a9b9b191c4424d97891a34fa6c5c5cb07e92aee1378aba916f0e5445b4d7f858618bc32f4ba1874a2e826bcc4851aa935d620184bd1ae935be25f864f1bd93586323868e8403080479a4d219a9e28020e4c1c91479091e0ef8199048e06fa0e4cebb1481061e0e4818680231bbc38780109a1f01dc0564d01999630a42218cbc99bb0c8466e4cf98b2e1aa42f943d1873e10641e84cf7883217046f84ce789ee38c47474cdf8cfe33b2609c7990e592e566098b94849f072412742358b1608d223dc4e908f533563198d8c993b0dfc7bb4c67860239a262fc6371d9108ce31982328fa3165c7cb46398c6e1f4214ec58b0c71065e0cb829c8deb073c37a4c2f8b2e17ca600c58917112fe61c9842291a707dc4694bf78ca63e4a475c3a10b4223aa574cae90f7a3e5a5e8c41907e92eb65b78ee48f6b2dbc291475f890e18b43da875e88c70114020846296bf2d7c7474ba98b363e125c4c33b1711019e0338422936f14bc2ef89b70fb92d7e2978b5e974f01ac74b4ba1817635fa5c4c40316c92d7e73787dc96af166c31e8b55890e18b43b0878516a11f0619a852b1cb51d7e36387c10ebe2d4675b87dc959f2ea43434acb81ca3c8a562c1f705a92aee2c18de6956f16b42058f2e937b195c4de4a93874a25621a3c32b068d1b162cc85c30d892a2e25d8e9a94cb102c2ec4a55881e160c2ec46198b6e186251cc4eb0b92365a51bc4031d3d0b863e087bf0d6e353c1704a338802137a476c5c11d5d0056019801511d9226e2c6889a945b18ac73345658f0a1592515c40b081e2aea505c5a3174d281e24284de84bb07e42e1827704b902ce1ca8e150166108a127c18f049e06a24f4c4870121278e2618d6093b70b4c17649bd86ca11f24dac4c30816137a4c4c5b91311263e32b85c90a4526262db8a0a92f325d475d897892b3173c75a47b789d61eda475c4b91ade1a1246fc5bd0cae151c29048858c5a37ca441c2d51c1619da432c5bd02152186089849690a32dbc7864827873212823dbc4311d5510de21b82a88d9310c425086c901dd1c8e0898b9a8d930e8425d468b826e046a16fc29305bd19f61d084b91a9918661cd8cde8bbf18b473045cd9b9a39c2283c5330a2912ce3238dec893f106474a447b89d6153c5d6443b860e16e40fb8f12886f14ec27086470cd218b43f187e10f0e1e1421d87b6865b301425d430d8b3208c2170ceff0ced098e75d8e831d4d08d62978638845f))) (q (ReplayFast.packedGroup 6 0x1b843ea8981147622242988a4f096a27b2157c0ab02fe092e0488a50848f02ac31f8247158e184407c8ad30b8a024413f899f02fa24aa123c247015629442538090848f03e452f8a51049a0c3c0e48a530156171419686111d1e1f4c0858981098202420e4c63f0d9103e605580f9048e072426380908393092c0e482ae8497189c19680ab048e0b840e480f90c8e1a3431f86150c2611342588e8f0fa61f343c28d4f140214fc04886a9097e2d7c3ee852b061215844d389bf0b9e092a29fc0ab065a185412381c9089a12c474787d50f0e14fc2ef84af131a15860e48615130e12cc4c1453f83922602258c4a30962325424c444d848e03e422680aa839302ac12380f90392113626180908393072430a8d69077312841d08a4e8393169c05582470c8e0cb414a86270b120cec29f84b104661f543e987cd0f0e1d4c3b08d4f1af6177c31c8a010a5617ec6dc85630ac20ed41dc80d10cba072416c88830c1a111c2268487113919761968589048e185c30a8e7d11d235a476e8dfb138517ee123832d015614fc11987d50f0e18e429586470f9a353c50085df0b4e185c17b82fd1316072473e8e71140907260e48a468bcf0cec32385ab0a76179c3bf87810f0e353c3e38db9063a197a29fc6151ad214fa2d3c0ab048e03e425f8090834b06946ea45419b5a377a259cebb1d4e13fc4de44af8906113e19d82330eca2d6a217c52f1b250b862c3853b1b560b5e2d586470faa1f4c3e687990f0a353c2eb865f063a0aa2131ce310465091e53880ab01f2191c19686270c2a130c257858704c635a41234263865a12bc2c380f9097e130c26380ab0c8e189c21782d7134226b46b684a305c219bc13189b0885f12bc07c84c30c2e39f44c58aaf05fa0cb42c380ab0c8e189c74085b714c10fd62e083f485af0c0c4c24247940616e41808e8081f30cb405580f90966169c51f80ab01f20cb42c386470c4e091c34980910cf21f4c3c282d6848f0cb405580f90fbe1adc2c38679012103e625780ab01f2191c196863f0c26184412389fb0a822a842e489e9089e2a942cb85fb150e10bc54e87e114da1a4c1cf8db51c4517ee71b80f88a8312bc0558647065a18fc31386150c2214bc70187e30fc21e443c285410f15091e25780ab0c8e0cb431f86270c2a184450083010fc21e141238aa10a5e3ba42a0c65d0f720d3c23f8473150d091e055864714021f843c2863f065a319c55284af01f21a3431386130c2216f44f4865d0a5638e467c82471b2914fe31f8a6c885f2a844328a86834b390c2ef40f98e4e03e405586470cd20cb431f86170c2a18440d28e7d1dba35a44c4868f0fc610bc2fd8a5d0c8e262434787e30f0e138431c8f330bbe14ac4fd86690d2e07cc0da861915c238e4572442f89c22b1c50789d913ba1f1456b41a58e861c9c31f8a790c2a18fc44480ab0e4e02444f484a9030a02ac313864705fa1a4c3f087850cc20b1c19687dd0a8214bc29f852b089e1f9435c87270c7e0a5426f818914ba1f843b087e30ea61e1c2c4833b171206942178ae08e8718fc5258727865a36ac2d3832d015612cc323863f0c2a1f346a7868f111216dc51e45a7815603e432386170c2a184473e8d690e4e1f4c3e68d4f1c061a3c3498a010b4e16dc17b8a09140639c40858a048e4f0cb430a87271d1d12ce32384b28e4f128c24d44a989521294495470b8c7e2a1a34fc63f14b917ee76e89d68af30c0c46444ef86c20fd2259cdab0f9a353c17e869281f302ac07c80910c7e29e427784b3130913be25180ab065a161c32386270c2a13bc7368d6b0b6e2682277c32d0af239fc05544b38156191c19686270b0e0c0c75640f982fe03e2227c64709663b8c516442f8e8613bc35f87590dc60cec6a0844f085e03f2277c8a51d76222a257c63f14f10c264bc897685af191c24385fa855f18fc4c940f9865a18fc07c87df0d6e36ac4c940f98c7e264c05586470d1e156407c86791346233207cc0ab0c4e1f4c3c28647130a121c34f866081570cb44da8a8f015624342578e8f0f9a353c6bd889b055e0c24547890d136a02ac44d82d70c4e0cb42c38727055e25ec07c86410c7e184c26184bf135226e42778d6c855f226c07c863f0c2a209c44f82af0e15227e05589b5151e0cb448684af1d1e1f346a78dc314d5209e542889f136a0cb42c38a8f121a12bc7478a7714d638dc413489f8c4e226c4da832d0b0e02ac31f872701f2185415789f891372a3c055889b097e130c31f86150d9235a456c489b913629244c886171cfa26d454780ab065a24342578e8f0f9a353c39189f891372a3c0be890c86130c2413048278faa1d4c5c48a5a855f02ec157470b936a0cb454780ab1b561f346a786150e151c8e1808eb88e1727e42dc83070d2a375426184bf153e29ac3918a848dc3161c33c467789023b5a2bcc6e10fbd098634a86930ac63bea0c8c26704c102ae5548a8f02fe18440558531132102ae30a8191065a26d4055861513f236ac3ea85870cce138425ac5bb03ee209c3cf40ab815612d44c58ab2896b184407c85bf04fe185425083a50af226a2055c32d136a161c07c86270e16226c55c80ab159a12c419d839b0cee1f543a983b91dba27840498956815718442df827f1376189c309859712ae0e846ca8d9b1b6a12d40f889e1142e19dc13580ab0fa9) (q (ReplayFast.packedGroup 6 0xa1417e843705aa21bc39787d10fce22c642c888b0c8122961d084b907ad179e43a857b10ce21c442d83d3114a18dc2f3886e914b38f440e858910b618dc1e988a5111e05f4142885505fa07d419685f110be357c42c48a58676018c03082cf107e00ec01e81a30f16322244fc1851011226e425853b1099223e145817c911b278c3bc86049117130c3024885898616dc73648778a6622c240ac5930a1d1f5e17982b28f3721c43c5c2c3107d0f4e1e988768d730b0c66d4675976a052460d45b3858630b2241c0bb170e30321e9c3d310b621c403080651c66124c01c803710be120c63c8c4117c205343f943d387a621c21a8c3511b5d0f4e42d803b007a16cc71e86a50c8227a443a84a7103a19d43e987d70f0a1ae41e988570f1621646af885f0c9612bc6aa88671e0e20fa3c5c17f1aea20547c7885e87a700dc01e85970fa2129c01b803d103a216433a87d70d7238dc1d0885f07a612f451945b390de216c048885b00c601942d987d314ae1e2c3cd85568f17216c2d987d314ae01840328497090e00e401e88650a7630fc68f84451a761abc33f8d048b67216c3c2878b0a7616cc432488390f615ec440486590ce1e6e2bd88748f1718b42d3885f1f1e05fc40a457385d215ca3a7c077018a1e2c687442f8c5610ba38bc4e10f361c5c72745a39cde19922bdc63d175115ce0fc85a31145099602580470af615cc13243858652016c3a78f2d06a5004e279801319390d1e1c2834685270a4c73e4279805e00fc13c482786060bec4ff40ed9dbe026c07640579ca212ea02ac18f00aa2472029c05300ae209c087483b86520d4a388c7110219209e378874906a51f960a48b168f971afc71087c782922c8a3e2c1ef1bf11eee49e894306a224ba3dcc15d15e11ed60f78da08f3b048456546dd8e261b723c8c45d1e3504ce1bb81328f173c9404a477f8bde2f8a3b2c39310011d8e1e48b8e891312244f4848a8eb701e40678094815f02bc201818a81fb039c07e475983d63bb23a1c0d5031503f609480fc837307340dc47278c4239f2152c2a5160d131e31b84c68e170b0c5d546e180c6017c13d46bd8b5216b4571469f8b0e04a406686c31a921ecc36786e5110a0254005853c8d3b2e9c1c984268d2f0e4c70b467181222a3a337c58f1425197601c8037007630840a88bc48c830244446463f84d609c441d46279a421efa307c9e90cc1182e69a8d2707be3052304c5cb073e0ffa1fcc5c1009a011c1cf83f88c0b16dc6b045c58b8a194c7b542d78b0218a416b8a128c070e24028846b004e0d9a2ffc1f31c1917ee32489b68b77397405745b38cda1aba2d8c67f0d5d15de6708f9c8ac702840538599010915863568d348ab71294600452987b212f420184211a55149e51786bd1c3112862dc8290889f16c40fa85910f3911361358cb885bb0b9c16e444982a22f5220dc39f1ee1101e2bb84a08773026c2188655111d0cb6216864f0c1d0b8e30485ff0c06182c2ad4233846638c462f42918ce20a443008f10852336e42fe8670840f0a4410382e2848f026c01d80390571072620d80b482fb026c031803b0072018474c412b88ca123207cc6530b8a03e45fb410b8a8e149c07ccbad0a4502ae7058ac4813704ac31f86150136222404d80ab09620724241864b065a18fc31380f90216113c2b08abc82172b84560852f1b92177a07cc0ab09620724241864b077203e4196863f0c221714123844f1356024425284c10ec5026e05584b103920ee407c832d0c8218fc309861101360244203810b02fa26aa085c5c501221b843e9810b0982260a203c0ab096203e404886110c2618fc32083b901360cb40bf85fa82fb05f449c409b8f761abc04d8af5093d04ae05584b103920cb43138295089a0244241842d0c9612f425386e10fa61d843b5878508921184330812b02fe101a226c3b90c7e2342203c185080d0ee607c85290b96113405581c909620cb431f861509061144048848d0d5e3d8c1dc4529889a03e431f86110d39113607c86110a6202ac25881c90906114419686410c7e189c30a85bf012212346b483b9097a16cc2dd8dcf089a0614484444d81f216fc30986110ac614a422682468b770d3c26985ba8773120c536844f077116ee32584831a3a36bc3b4875b0d6e1efc37087b90a5613cc64987b5154111360cc8d9487c70e7c5e841c98c7e1b240e442458c922a820e4c1c901f218142df861104fe12c4055898702fe02420e4c32d0e1612c4055861109c203e40e485870c0a024437087cd1af61f4c3c287610faa1c8452081f70a7e2a04253848d13d216fc33382390c4e0be416a860d0c0e111c3ee8335067613cc2958a531c7211340da8b6f14c616ec3cf824507c6324a302c70b039202ac1968dab0faa1e647208a82839312c407c80ab0c2202440e489f10a6205fc4c341878086061a2fdc9ab0a7e269a04dc7bb01361aba2fac6af013116ce32583510b6610ba258ca71030a240207cc0f90961169e32587ca8ac716f473c4561812214fe32484a716bd131e31c87870f8e121c25287dd0c0a2fa225ac195041503e6055809101f20614488426384c618e2258c0f914f511362cb861308322da43e885f50332021410c820a861332f42798c84855f12f449d424794a20abc196869f0b0e199c12380ab09c218fc30a86110122) (ReplayFast.packedGroup 6 0x21bc04c81f38c822a3a01cc0170af603ec00c806300ca06fc01c865318620d7c2ab40398072018c03082d1002e15ec032855303e6165435285bf0be6099c3cd821110aa1e6c5d5883e842301942bd80630aa603ec41b883d107214bc67741f38072018c03082d1042221bc3cd80650af6018c2a9821503e633ba10ac0fb107a21fc604884e83e707cc43b421181f6018c01c806105a2019433f84970b661e6c5e68835112e21147c488948073018c03082d1002e15ec07d801900ca0ba401c86a50cfe155c24b81bf18621e6c10a8bcd0a6e225201cc06300c20b4407d82e90dc201942bd82310aa61e6c6778037007600e42b98bd30422323201cc039006e00ec01e8c23178e329463f815109e61ffa118ce87002d085607d879b179a20d444888451c76208a00bc0171022061445741f38a7614bc45d41418b2a16fc2f940819d0e154a00bc1410af6005c25088710c8e08543f187df0e361ca41808231116607cc040887d095e07dc41587371c5a201a0f9c23110e203ec02f8063002e0a040a084a10076372c4158c2b03e62132118c87101f6017c0318017050205042bd84a1063a00ec63382311106372c4148c2b03e6212a118c4a110e2319c1808647042a1f7c39487e30e3605042bd80171f12212c25788291ac61ffa10aca01094107ce17382b28103191c00b84a110fa02044264141863a21d2040c2870875005e18e887509420c042dc8141002e191c50087e30e4217fc3ef87290462083407d86e104d60c7401c80370af6020442582b305ce1ffc441817b030a091c39b80c7113a2eca040c4a1060216e40a080170c8e28043f187210bfe13842c58d5b010216540f9826b04821c6c118820d01f61b84030805f0072018c03282150426031c1198c25056605443f84233807200ec01e806300ca091c1198cbd06120ebc669809709921b4a119c399006e00f433f83d70ff20ec41d78232848f05440aa855f1851005e11884a102820c040f9831d002e28043f187df0e361ca4461857b116a213c15982e7101221fc7168736802f0c7443a864d0b2a15ec11884a1060205040f9820d0b7203ec00b8019116a22f4427858b09d616f415982e710fe082c3ae8f168463050410680fb0dc21284135830103e616e418e8669007630ac118864d118615ec2ca88b5117a162c29381a309d616f438b887f1902320c1cc82db0af908c6250814118560c7450087e30e363864461857b11690506250831d028208c42ca82b3048e09b478f88a304ce07f42eb426d82821284159881b105a191c50087e10f0a35544f48822848f050425082b3048e206c41682870c8e10ea123c1411e3e0acc41f826709420504159879b175508c641788c31e3e166413388a3056607f4429870b1101050618e8283105e230c2cc84a1063a00dc01d8647028222040fe82e50462214c1808a0104ce0b0c6a841418c8e12842dc831d007200dc01d803d060e07dc21d86910e6638043008285050e1efc3ef88530e52305c12382d91172203415f8141064a197c136818502922274170428380c20194460857305d20a0c33f8497086e16ce031806105a200e401e887f108216cc43c428385d212841418267086e175e43f88410c8e0b0c1808d511c0110de25085d7050e10dc21d45d78fde0614424428380c6018416885950af612842dc8037007608c45dd81f10a56175c18386910f02177c42588a5050621122efc4a1006e0a1c21d85fd0c8e20242ef80390646197414b8c288bbf224c0a88bd28baf128418e887f11062104323862b0586189c32f45738fd6061441244af81f6017c03182eb05023c7a250c0fb10610f4e18383d2886f191c43843d383ee128218ec85b0c6603ec418830110e2191c70087df0d6e36343f942e18a562edc5d842838c72210a131c82f0af620a211ac5ab0bad08ce01e8cbb0cfe32b2101c5ab1a8903ee42d828301f60b841e988710c52191c101885503ea3bac3ea87d30f9a1e1c3c28d4f046a215c119886f0b5614ec6e682a90cbe0c746df42358f0e138433484af04c6177c30c885f0a5621b475d8858846700dc01e87d11161080e14182e101f621c4101888f107e35940d187d504661e1c42b8235053a21b429d84eb0b92365443742cf8b26142a141c3d301f621c417086291d0a1f4c3c28647050600ec01e886710de164c28583fd0a561e2c32f428380c6018416783d301f621c417086291d0a1f34106866d0d1a017c2e885ab04e21a9c141896919522154447878a85c3207471e886f03f20f4c07d88710c5200dc01d803d0b561604170823104ce36cc3ea87990bae14ac29d850b10cd0b861e980fb10e218a42cf82e110cd03ee2f38875110e179c21b887501f615cc41088a510e903ee43a857b0bce10dc46688d1123a0b0c031806105a200e4032887b103e21e471e887d0aae1fdc29d80fb186524761e9843d10b523462bd83d3006e00ec425881b108607e471e85a5046215cc426826710ca2102466c875086e0acc460c2eb1039219617e899a886f21d42f38865110e018c0308437052a0b440d1803b11820b0c64348c1807200dc01d803d058632346448c1f178619fc645844502ae1fea21bc437110f221c452c5a1006e00f44524437886e0acc41f443790ae10dc41f82e710a922fe6a7888a886f08340fa89db10b60f4c0be8037007a))))) (q (q (q (ReplayFast.packedGroup 6 0x182e06680d517911776207840b132d176e09781231831066e299819a8ab317742ac85da8be7136c66145f198ea056c62d45e7864633922efc3c515f5173606f842887a3165c1e845b3808200c435a86eb091e11443d0450588d6125609c849487bf1144155c3df15e21b7c155409781a21ad436186d50d9e2c5420180968543026c1508624869b14141a6457783b63dd21acc45b12be0fdc1ac438b8c7a166c1c58e5a8abb2a8c207840b157d11e632b847889df2efc33a400b847e002a259c15d02b605845f643e18aee31ea0bdc17b12fa0614463417b82fe05ec47a42fb97f60f7c65f42d98c160f841ee8c0a851f172c277428d851a282c4b2890b0d4a1734488428d92160a3430e828f06be2442147c5950b660bec30b86850c460a1446a8905121a07d425c864705aa157447e872f0be21f9c47f8dd50d26242425f84b312050a362d982fb051a0a3c142890b0d4a24443fa88d5120a24340fa864705aa1cbc3f3888b1baa1a4c47f8909097e0b6452289028baf19ac0fb85af1ce63e1a2e6c4a30c46243448284b911fa175c0088d6911fd0bee14588fb05f618742e6853105f223a22ebc90d120a121c48045d5871a10a22e6c2fd122116f6327890285f716cc17d88c88b670a2c47d43b58b061e643a983b50f8217522cfc1f909d2167c2be4005808e00122d1c195035d162e06f838d1649065e2818197065e1892093c0db008e04fc09342438c5a090a25bcc9f0ba612da2c4c025003e082a2bdc4811ade12fc212457789ae31d206cc0d900e515ce02581e300e5157e0a38c428aaf0d1c351834c84eb09d469a4553881e100c49a454992aa24942028932805b00b4556840b155514f66328c750ba631f229bc4d709aa34ba296c1db167114a6625816317e5149e12a8e530af911262248c368a0310c44a544f98c5a183a27bc19f057e0a0a1c8c63b050e0cb21a4c06f1d390cbe1c8832f06910d161e2834489eb021459e433d89b204c419e447381a22caa008c4c311190036018812901a61ad2005c1cb00221b64056800b001a1c421edc38707e22daa129c34704a63e4423942e38c0236ca121c48716a109062de85950af902d620f80b484630e5421441cf8a36363a065c2e303ee199c2c085af04de376c3ea87cd0fb21c843cc879f1af61aec12182411f0e3bc479b8231064a032c1ed81cf1d45132605280a7003e3af2254c033006a161c25444b78f56371c6e144af8a5a1452254c63109f100160028696877300141dc44a1800a23b221bc0051ded10ce00285cc8763001451843af800a10ca1d3c0051eb10c7600287ce860b00145b942e1800a35da16dc00511590826002820885b300146eb42d1800a3712167c0051a8d0aee0028d98805700140154073800a01ca04ec5bf01390ae62db864f097a1a3c3bc8d74835700141c98e0e814701c41e280a303560d320eac3ad0a51042e2de810a802707540094133808a04ca0c3c033030d0ade2c48f72856b02445384015808600520e4c39f03910ace25384a8812b036c04a42ab86e620ea07ec14701f900de1d38036853b0314687429b81363a4a141c09b05690a0604d82ba84db026c15b42638136190a123c09b0a0108ce30986150c22041a118c3051dcd023e31b808e845b0de437a4015831e005210ac62d16c1084601a82aa840b2bcc26b8e27017107ce52b8da91add068604d82b882fb051c4ae414d829a27a45478481137105364d789ad090a26ca0a0c5490fb5049e00288b68203117458b40fb805e1f2a076c15b021d02fe1bd803501aa04bc35f40b982d2062a04ac3f1017d023609e8918810301ac034855480cb0e4c3bf4063819a1f1a030c13d01d9017e3258485145900f601e8b03095a25c201ec4ab096e256a01dc32319b900e6093810e806f081405c808c805b103c2028ab0803300140248e2e802f05344ae400581f620c4002801710a900160408005007a0be400c8c1702fa0a14562872f0fb236ac4334019802e001401c87d6802f223c0024007861e15da002c005000e03ec1378830800b0014437400780c6018416880fb00be001414080390f361abc6544005907e005c031806105a20204438863500c60194161803b09e2161c6d587d50fa61e1c3928785003214ac2a9865f053a13dc27a86650c0e192c0d0837d0536110c74385eb0bd204b4016800702a20012003c037005a2f1c5e780d309ba1fa40804005819a1a7c0028007012a1b4429e4019858600ec6d587d30f0a35f400c88ab030a200a01dc03b007a05041678866828307cc31a82c30a56216c4f485a31e15006632980fb0032018c0df8e38810321d401cc0fb00be018c04082810b2a00e400b8211159d020607d8215010218fc1088039196d020610880170af6018c03280810281085601c8037007608b4108806100c60acc41682d10d72206a108c039002e15ec33680fb00c2017c01b803b00c6019435282b30aae0a04168822d042220b41318819103620ac161826f0a76329a108c57b002e1a9401c82b3007603ec02f8063050218fc10888b51696213a108c03900c6005c032857b0d4a155c07d805f05020acc31f8cb500c20b44651889a8073005c2bd806100ca00e417582110d4a125c0f9806300ca155c07d86e1030a227c3f687ff0fd6201c3fd853b04d6121c66442118072005c0be861d1bd6) (ReplayFast.packedGroup 6 0x10642e08119167511ee607815d18ed11de23b8165189605ac624423181c217b411840fd81ce2d1c07e447782be056c62b447399e60c7c66b4257874a07ec12b444b81aa034c660426d863a09b2219c45506ee122a20ace271de91046240894e87c30f844a343ff890e0f86242893c879f037c31d8b8e877f136466343a383ba168c6064365999a1354662423b8a9208ea16cc3a1074a108203ec5cf0b3d01ee03e807b0f3d067625a820b033a0a0a168c4870c5a112a139c57d010a12d2037c06f04e50b3604d8688857b103c252857a85471294243801084e70a8c26a84d71a5101be268827280cf01bc03342a39a62137469c427389b2136c695426781b62fe210fc5e1043d095e2cc8dd884a30c2c219424b857a237c6c7423b8aa6249a111c64705fa0a1c2b28d54843f17942be42178b820ffa0cdca47143219246aa41538e5e2d62068c047009a0a8a048c2f9158900ee3a58414805b174401d802d012203440a9824a81a315c42e886af1bd1024627484eb0ba21ab423d819b030a11da016c02d1ada00b4364803b0ba21a0c1258249042e3cd2016c0ef0d9200ec2e8867f049238cc36485d10076092c1758f7f1dbe087c17482230cfe1a0c34080d104ce094412b8db71f2200b468c8c3d19ca324469b84f30b4a0a5c47b402d8ba208ec048802d10ca187212bc3971736188c5c981390cae197c28742518d9219fc3408da2849715445d38e05092d09265ec8af9092d0246048866908162b0a0a8c139123103d612482510af903462e8803b0726357c166403b8a3e00ea048c40f0cd100ee07785d10b6217440a8839701de00ec42380d110022e6c09f813901ea189c27f85d102a20e5c5cd806d0aaa03bc01d80d1100204e407a88470c4e04fc5d383cf077e087428c85c90b8e0b6429e403b81a205441cb88010ba22e6c036813f027215541d1847304e613fc2f88e570496103c2028a8f01222b5401d826f1ba6095c506424b82fe092c5474273872e2e6c09c813f023e20041d6862508a21a1413983e10c2d09ce1b2866300820b44289841104e209cc19187b317a511ce228847289ff357c2ee44738c4e11cc1b240d181a22e9c043ce37010d0d966278c65179614dc61440d18ba205441cb8b9b00da155432b813f09fe20042af83490b660d9468585d108a20344289840f080a08ec0488ad48abf05441cb8b9b09fe04fc40083ad1a16034229bc6bd198513fe27f815088e7342c23943e189ae157c1f0420580fe0812294c32906e60d5a076c4d70315034622880d10a52313c5e580ed18c914a6331832317a603b463640d182b21144068447384e209bc32e40d18a6e0b442898e6309ae062c37e86ff0dd6388406887a1189a11cc5de451397ba316c661851318e912ce259852902ce185229ec627119e232c20585e682a305441d1c5d11abe1a720a8ce3701de2e9c2e98087074614e4027864d0c6a18dc01782d102a204a429e8690874703bc2e983a28a7b135c661853d1a6d174e33f84ba87470e8c31b45b3886211f2043c0a1010e357229ec1d90ba6348c58486cf04e222a429e40ed8a26174407480ed0dda388403183ad0c62108406d83d90d2d144e07480ed0dda388413888a887471144349853d0746144c09180e9021e1bb4710866511510e8e2898123074603a42d9810e8d7b0e8c3d085b3881e16ca35cc0e901d91a8e1cf8d8a8d3f38dc25d469790162fea349c53d02c21932348c671127d1a165478091135d02e606380b8840b0354102442f8c9210ba1d1c0cd0fc902d62e080b481db048c076428f87460a3a1a2c38d06890906275824087c717041f146758c360182057c0c7015d0ebe01283ae81f7033407d43b181360ec2334cadf080a2b42332c271198517762ee85e685ff0bfc413421d810a0872331c32318a516ce70f8062824304842d9465f9d122c9c23e42b5856a2a3a32ecf6f06461d3c5e94639807618e465c43318ba21ab210dc3310332086a327c4db0e85087610e809e8c9b34d470d8cd08c87244c7c488f28c8336ec6de82348c7f031c0668bae8c770f2c31d457f8afe16144e846258c7e056c0b08c608c470e5c3e442d985b225d4137862085b30b6431140d18c4a30a2067c0cf01a2330a31fcc4d02ce31ea30bc63f0c2e307231fc61702922ee20a8c63702a218d22d2cbdd02a230f20dfc199037d08762d2821d0af903260648cd28c77021404f4639863e32a207ac0470f06020c07a451398c6313c2e98c5a819332642898cbe80170324005463797962f9c2e98bdc8c6b30a462285d31879189e3138bf502c63132184c30919a518c61c984288c5737d40a2462782ba056c5f745e78bce330a312c3231869188e61e814718e91886614814718c9002e092800a8c2f051c0a88bc081eb188430f80f48bbb177430b8405134907ee0fd82ce844f07b406c42198432089c2be461d94562b6c5158405159115262e885490aa6102c49146198cc617f4332456d92fe0bf44ca422b8b561af20d3c22b034d15762b68f6884771574547420f841e08ec3a746178bba2662305cf571da50b46069860a81eb03d4168461582d22faa2a7c5550a9e07a47c6416582b605940b38c708bb731440b08c468a6f04a42ed41df864632ba025c04b03be01ca13ac53704e9066e0cd8a8e8c2701dc57940d9808e0362307c16f0f21)) (q (ReplayFast.packedGroup 6 0x32fc0468159189e04940a58c6501d23344268845d0c1e06dc080800f179603540298cc307b205da08cc11917960eb465f8045011a071c097818f19860f0465e837301f631920c7c0cd005e32fc022837503ce0c9c2094119875a32fc04683c9079a330c65e812f01aa063c08c41e7997e063e1ee8cd0823301141bd8035038e1ad43a2821100da01c45a18413070a1e5a046c1c700da01a4038815919520aec0f381ef19323214669818f08ce046412c8cc3052632fc1e583ad011a0f3465e830906520cfc3a0873b0e261d14382835504720f6445382fa811b032466180d5190a00cc64c8043199e052c2f98237024604c40948c4f199630a4075808d04660c242b5850d0a4a2bf21e5ccc303de04640f38c8500d201c403682bb1932071c632841501aa00cc02186b50daa1ee430a433d999e052c3274293995207bc233811903ce3214019806900e201b415d8c990086096466180d5038e0a4c0ac854d046e0c9e26b8cd08527048c0988129189e332c5878c2884b332a40f784670232079c642803300d201c403682bb1932010c0e3846d197a0c2412c87731ea6159c1d683cb0ba230bc66781410b86229c5fd80c70a862bbc149832708a20cfc19e873d19961afc2358123189d150e6698cbf01920ca42a18b8d067d096665481ef08ce11b40f3807100d2056412c84290796142c423814b199e0c2466884d112a109661ec81e703de32f408c8c85006601a4038806d057632640218cd3038e391c2e08b1d04b23b3c6328bfb1dea1b6439c86c306aa048c0988cbf189e013c665446d8b1623142e085f68233334c1c0837f06f2330c65e8cbf0b162314195811888cf34346688ca9179603340f38c85006601a4038806d0576326402181ef19a6071c0ac83bd1d42332a090cc4f024230a220ac12302520d4c62743bd82620e0c26a823686a714e4614412d900230a207fcc2906e20e4c1c68387199632f46808cbf025a0ca41f2845506a61d1c371854d01fd041e2368467020d02e6063841501710e561ca857284b303340638bcb1d9e2fea102c129028e081212acb27197905de0bb8175114e095412c83bc8c2b2c445fd460b81aa031c661800517f5052e667814b18c91816668816118c917e60918129189e369461445f781be0f142b144ed89da394c2d98ece838307043b188470ace166400d45f189a233422f6c48d04e9179e2cb839f0b82391c04282191eb9025e03b803f019a00bc04b82368bcb163c742871d0425085e10b866e8bc3012472644f784e2271a1d1c3a303ba07943c442e38c52191c70440c38e521adc1718090811302242f080c2864b1f6435d87d50e36084c27b83248753191c7618ee30fb907160e283a88bc71b7414e436b849a2c7c1b543a9875227f223bc6291e01059623b816b02c91786045857a8aab3544154451f8a3e155200dc51f003513d628f84f488d3147c23441fb8a3e07ea12ec51f04b90efe28f83be8543147c15042018a3e0802288c51f0a21086628f8218879f147c1e7421f8a3e087a139c51f04e503d628f80f4843b147c10e421b8a3e086a079c51f01e5177628f87c2834f147c0d345278a3e149a280c51f0a01065e28f81968bab147c33a40618a3e01822b1c51f0ac5174e28f8c26875f147c1d745cf8a3e1c522e4c51f1e69171628f8d948b67147c508429b8a3e0a6a042c51f010916c628f8ae6820f147c08345a58a3e178a2cfc51f180d15f628f8782877b147c1de44358a3e10d22bdc51f0af915c619483568a0f191c486436f8c9216a428340a5814e3bcc03480a484b70bf447d416588ee05840b28c48844b147c11280f4816318cc3148946814b2c4405280a704b6008405841538b72054a1b2c47f06c90a4e1b7829281fb051c07e4119823217e21d5c5ed075513ae0a484ea896b038425a4385806a0e1204bc03f012d0d661bb8358867b10fc19e401380261afa250c0e30235004e383873d002509ce0d3827283ff27e44f8848513e5006e010801b003e07fc25045559e1e15522b6c3870acd12062408a848acf0f243b941e383c606fa016c02d091915963238d250cc1157e1e28b268557330c65f8bfb197a0aac632455d87ca3bd22abc65b151d15562ca85e109eb037c27a430799f61354183446988d238fa1d4c2fd0751154e0e58d4888af0e1c213445388a6115a2a8c6af1a65095e28f82568a9b061415a453d8f0a355a29bc3a51ad21704026861f05c215f21a8c65106a1102e25e840b140d0c1e26e8cfc82a70c1c0a98ac483f717142e583a503f615f228bc61b1ad114565ef897317ad085e3148ed0809b011c026821683f707fc0fd444d86021132241cc131f0d0eae5ec82da86970d2c2ab43a9860227aa0dac5a90a66145c28a81b5069e120a1d3c6051b523b2a149cd9d06d9097613b8e1504ba28445888d8f0ab9081e3e887bd07c5032e17c80ca80571c9c149830b1b6a081c0154265861605e2015c3ab07520994015417982f20e9a25bc567096d14662cb8c0515d20f8a24dc52b033e2bfa02bc05709350cce32c83328a27170c13b85f689ff30e40a38c6e8163369c05844e999b20c8c65943bf89d210821b2c365099e0efa275c15d1b0d07360e681d7193113a63058af51e9112d62f785d4891715342a58072890f0e34744415f82be344217fc2ff0ad90efe1df8ccc8233) (q (ReplayFast.packedGroup 6 0x129c69e84bb0bce081a07bc9e909022a3a026c04d000e027e521818511f501ee135821709361792026c0d70c6607dc17c81190fa61f343b087851af628bc16a860d050a181c4c5804d15122a644348a210a02129c08384f9003619dc15f89d101ee0684135819f0bc9013606b81190f9a35ec5178f37131607dc17c82d50c0e18347bc87d30f0a1d843ea823902b2357c1d2809f1d36013434c84a30036042c15a85930c66199c0838243021e19dc4ea85b50b1e3cc403d80fc823333547858690813f0e9406b85cb146a093458f8e110c22186c44482070a32027c0d38814820f2a1453f81071439043e54a8a9f1446041e2c9809b0485035e06b8101951a061448540fb81360c1420340eb9966135465840d78bea0ad2067c5870a5e11da060c1b50f1e1ea405d80c11e0a07c40c840c98b3a2932060c4e30b5214cc0da878d0f1e0b2c3d483990a8102ae4f48410813f1ef41e086a2812f160c2078483145d006e2cc801b04ad023639687e304c10216636816119d901c60bf82b480d73e1c474405b810a00da029c27d0005004e1738e90801f02ac6d840098a060cbc150400581d6041c08d400398ca01c466580030bf2021c0028d0d0c4215f476f8cb711f2002415682a51002007c6428ca900d60dc41c783970142027c01981d3197a334c1d6820d002500160388ccb000617e4302808d000a04fc04b8c4f01d2123424b89190e7e11441c98cbd197e003c0878cc306521cd437883d90e922c6a002c005012e313a002cca9011a021c0388ccb000617e4020805306e20e4c1c783970712330c65e8cd3197e00d40ed85770652016c36c8e550e621ee40028bfa80a7021c6548041011a014c0388ccb000617e43028801185200c4467857d03822fec661805d1ea205b437882c108123522046c0711996000c5e5808d027a369462780c11952125c0388ccb06e20e4c1cb8cc30a5a334a060c08d054a32da046c097189e30a40738bcb00f2000c2fc8605011a039c78e409780e2332c09c82b5092e0e4c7a7408780e2332c00180d5019a031c6618bcb17f60e4c729849d079213b442340838e123bd2038c0a719a1000e06782b500063d3a002c08301ae2c446c883ad193a3212001c2b5012e2fec0018005027a04fc6548c2901f6313c04b8bfb18ca188466884d1199e01c41ed83ad07922f2c03180870d9d01c604b8bfb01b603ec627800302b232fc22e87a10f3a1bcc3768295052e1c4c7108cb7190a01c40ee81b3035e168c64c81cd004206340de81b9019208e427e85b1018103fe1fb86b881f70d4c66880f701f603540668cc3179611b407f8ccb1a02135453840ff800604e430540fb81f6025c5fd8c65028e04a46688173000605640c5863909aa135c09b8ccb000a330a07dc12901ee334463281590dfe1c04371876f0a6a03ec6658d0109aa053c4f48ccf086632fc59383ad079a06dc5e540fb812e2fec63286e30a6a33440018139000a330c26b8670812f025c63240cf99a2332c053c4d5151e27a45384097815205d429c8097189e30a407381290c42031c0ac80a71dea1b5437e8cd10316081426a8cc3199603fc79d40a7985204a43108097189e031c0ac80a70316334410283e509aa330c65f8ccb070e1412053cc290c42039c03f81590c55025e61480e70c4201fc0ac8087011b1be40a2408782b21bbc02e4071841a08a44548bca80bb048c77c40178a9a23a2007c393071e0e24155400398ca000c00780170792014e66785f10569005e7a782b48007003c1d6808d057e05645e580790006343403186cb0dee18e40b98c4f01d20512001cbfb00122f2c00783ad000602340e3806900e2056409784eb036e03ec1ec84091986115c2cb81411c6e0db2007c003011a071c034807102b2005c0048bfb025e031c029842300ba0f645e58d0d162a334401780b90db21b5c26884d50d86333c6658801001d014e063812f038e01b403480711986014c04b80a1010e007c1ec8ef50db21b0c01881051851025e5e58d0d012d021e661812f00fe029c050802306ce11440438c4f08d63344665827515e638a42444087818e03a448d86f11e7a32dc1148c8480bb17343b983ef0ac5014e1bd8254802f000c1ed8cc3011a071c036806900ba05641938b111a1a04bc1ed8bcb019e00bc66181b703161ff41d98701046e15dc65e840d19a60d1c2458954801f22646148cbd01ce0cda001cc65001e32fc04682bf038e01b4034807102b2000c5e58d0d010e2fec00b8cc306ea2ce40298c4e802f0564038805d00d201b40e3808d197e003c6328003179634340438bfb019a00bc022842919a2040466981e90916321400b837706e6332c7c88cbc802f0334017812f046e352426a86e51996005c0964101811a011415f81c700da01c40ac8379077a332c31c880102e60482043c0cd005e04bc0808087198504061ba8096810f011421183d91dea1b6436181330201000e001806900e207040438cc3056a13747638cca8007052c667808d025e31940078cbf008a071c03881591d361dcc66185f306ea035419e82370dfa1bdc001410186e6332c48c8cbc801f32fc08c800f18ca052c046812f199e0eb415f81c7020217c40ac81b703162f2c381874b024a32f42368cc316023342092c045006a0dcc11b4101818e2fec029c1730c71003e08c8ccf075a) (ReplayFast.packedGroup 6 0x389408841778aea15bc06d8434825b04e4096416d887235a20b3c28702a5011e246806e8037011c00d414b808e09b20a2c0470755050602382508267011c3e2412d808e06aa095c0470f69049602384368243011c18e410f808e0b82085c04705b5041e0238df881f7011c10440f9808e0b3a07bc0471b4101ce023807281af011c17085c480930ad40c288c8808f035c02380490966205a06bc047009205d2068c5bf0af5033e212868e819325a43d28202818316b453240a58bb6059c0ad8c6a812709ac470404d84de23a201dc365198a13446634015802a397c7c780bb0c221914329804d0ba2035c15a803b1526024c4868a9f13aa09c42d4858503ea029452d841b0c12105c200834f0f7a176406487a915321e3c25740a59e121ec452a40938b9600547c783111cbe194c026848d0ba2035c549803b0cd60ad432280cf0b0a03045408909090a03440528a59012612b428a40d1856a005472f86531f1e172c7b2804d007619ac1888645019e16140608a81090a174406b848d1526184405d841b073e16843048417079e1ef42a783d7019219fc54a853b1a09033e2e580151f1e0c4472f8653009a174406b8a93007619ac32280bb13a603042c1857f138e18243de838a807701342e880d7002a01ec01d8a9300b901ee2a6890c80bb153446a403b809a005472f8653000e2e8479c8a47069e1004138803a809b01342a6890f0a9a00547b286a51215005600a854d1216017400a80d71abe0ad40c288fd120223a4481890d0b06103c252864b085a3e2c7c3890716ae1ea202ec01501ae0e7c50a403b8a660dbc3b38558802b01342e5803b002a0e7c20c8597180a0fe41f180b700f61a940038aa7048a2a8454880cf0caa0d8402e869f07a901764fd8a4b04e616d42718a91154e0d3c53c89e900ba10bc07d8a9b02560ff41e6806e819f27ec55085b509c62a9c1228a4b07c60d3c2cb839f040e1ef45438273090a10bc54d83fd00ba29e203dcc05073e172c67b86a11c8e354c0f68ee10432081a00ac517007601342e5827f146a0d7c54882f7154e09145508a5d002a2a6c2fd8a78802b27ec2da84e31496164c3358a5d154e2a4453c84a500ba026c03d80150ebd01ee2158888802b026c14a8a5d14f21294278860d050a0a24203806313ae2d542c8826b03ee19ac38c871f0e563cdc2ff8e35042615a403f839d0029018e7908c1680bb19ac5538a271d5238ac7958a2e8077172c329803b00ba164c2a3852110a2148a02ece870d4a013401d85cb154e2a6c52e8a91069629e44f484c7094a0cec2958ebb091a12ec68d403b9d0e1a940268a91154e194c2cb8f55150e3bf4242803b0f0a355451381fb0136042c24f403b9d0e1a94026824d061e194c2e58a4b13f61cac5178a270136042c54d8aa715223d545438485083221cc246803b14f10136336804d01ae017406889f90c5201ec32989f300c627b41cf8597180a0f8c05b836306ba033c3e9811913dd033e4f888330f0a169c295821b059d018e02e866d009a034403d81ff13e627e44f8864b00c6026c2c68d5909561f4c23b87610a5603e44f78d4b13e901ee03d80d10cda01344fb80d713f201744f8864b00c6026c00385cb073e165c1f182070f7a09cc28783d103fe27d425180ce81a319b406b8de1151501ee3368a8a80c7017433680d7000e153416480631cbe0c4405d8de10c22191470a82ef0746243403d80d10fa6290450c853d14850346333862900f61f4c3c280d101ee3e0453e8a1f1aaa2d7466c828708a503de3e987850e4a03dc07ec54d11e103de14c8d7f0346355c2958aff14fd03464e289cf1af2273203dc6291d0a35644e340638a9a19b402688e880bb19b406b8007009a2c7c7c782f713d627e44f989ef1e1627a43e987cd0ec21c943c28d7b00ba279c64b82c30532270410a8619033e13cc2cc83350a56142c4fa405d8cda01347c788330771013606b82b5009a08e40038a3f10ba29dc17c862900ba29cc2c38dab0f46003c3e98a1b050a181c3c28d5f14de12142d386610a5614bc15f8a750ca638e45b7828300360bca02ecd5f01ae013453b8007056a29bc325848514ee18a451f81f710ba006c4e5898b00f50136338805d163e195406b804d01fa161c00386790fa61d8403185e908323aec08382f70b0e11fc4f485e101ed018e02680fd0b0e017458f82f70caa035c00385cb01a20a3c03189e901ef29243d183b11449018e07b806309e2161c33c87d30f0a0bdc1318633074a03441fa83fb08ca11a405b80fb050a003c0cd8a4881ef1a7c0374063874a291202ec0d70472013427880fd04c6161c00385cb091a03dc15a86790faa1e1c254810f049a048401dc4f10ba20f640ac83a507ea0fec03184d302e6135c06a8c5d18ee347402e8339067600ec378406389e205641fa83fb09a605cc68b8c7318b20ce419d804100ba048c37686f11c42018c5ed81250b2e166476741258af609cc64784f31a5a17ac0f1844b1982154c64d41218ca617a471c8bf707d60fc410f81bf00da17740ba410f809a161c06b82b50cf21f4c3b080f7021e1064083410f809a161c06b82b50cf21f4c3b080f7091a172c083839f0392081c2cb821d060d041e2538633111210ac223833b14b614fc52c40fd9aa63a1c07e80d6809b035c0268e871aa603f624680f7056a)))) (q (q (ReplayFast.packedGroup 6 0xa8414f8b3f16ba074c0d7402796fe04e40418b351eda2c840a3811b004e00240ac800116e2001404a8b750c060e241ec80b9163205cc05d8b6d05be0dac0e24095800a13942718373161a2ddc07683dd100a1bf2041c00902b200045b884e509c61384228846b16fe2dd41b985710e8e1ce439e86d90eea0cfc1d68b3500da2c642668b7507b20f741338b7680db031c2ae405589aa2dfa000c00100972ddc15a84d716fd00663a2876d091100266d28b3516fe2c840b080d911910006000815116f100061c68019169e012c004800100aa04dc02140559b4a2c8406c807301b62cd404b8b18801300c40178b21161604d406f8072800300045c0838300322d3c0ec81590096034c1c68005012a2dd41958b7f09aa0024228811300e6037c06d8b0b163209e43b880dc801300147b68b3716422c6406c803f046d000600c8b4f00aa00045a4806d16ea002404a81d703a22d7459f8193048e073c0cb400989c600c4019886b01062c8459f851b005200240d84095808a034c00284e509c61ad43a2835708aa2dfa041c033005e2cfc2ef8b0a80db0cac5bd83c300d900060e5800080ab056400c8b4f01a6001402c837716ea0cac5bd83c316fe13540368b4900aa1c3437e854d031501b6596851d033230442bd405589ce138c036404b80322d3c0258055170207bc021406d837608f411f8b6d02e62c6202ac1c7070600045a481e100870c8c5ae400182b2034c0028001163205cc1908b6c8003010c27384e3047e06ec386870f0d6a1b6400080ac8097071c0368069071a00645a784e709ca045c08e8da5166a007c07180f108a22c84025803116ba04cc15d8b8116920e0c0218055001a2c6403f86b080ab139c04a822d16e9012e590801f038e138c270804b170207a41ca8b3f16920a5c1278239047e02f458c404b9642007c2288b35071a1394271838302461e4c3ca87450dc61c1c1ab814f02522dd45be8b3f075e0f041a64019810600645ae804b1eda2c8406c805516f204b40e381e5166a2cfc4ae8f2902510156041801916ba012c7b68b2101b201540838b7d0882040c59f8b850bde04bc3bb812312a62e02097cf6d16421b9c0a78b348207074c0948f290205041e5ae83c10462155c5c0404b81060e340258b79056a015626c8b7d170a0f0425a404b81c204e4096810b0096071c0f28b811692015459f401983d6006206ec005091103660a38b3481072ddc0418b7909ba0ad204bc15d1191020e3ac8b5d16ee04e41c78083170207b4113810716320374585849309ca11442358b7f16ea184c36f8b40810704e406a800509ce13940ed838101062cfc0f2807301b2037458c8b0b007e00bc27d8077012e1284358408383b600cc04b8f6d166a2c840948f2902f9015601984e30106025c02a874c80330e3407080188253139c27082970351048e27184e10cb6076c1c18544823f13942708443068103b606a80ec812f11ac5ba8045000a020c1bc8b3281071394271845108d62dd41bc8356800b048c5978129164204bc5ae813116f2047c002406b87ca020a031c5b709860fa2016c02d075a12ec480802d036a0eb42e8806308421542031c3ad05660ad2016c8ff036a0eb42e8802d0182018c21082b500d63e2c480406b920e0ad41cd85ad0c7a166c15884a3076a1cb43bd840b00d627a426f84c5120623247c788e913d2174455d87a91c3a077c124830680d724f40bf8501119204941428f8f122e02444744063818200b447f839b0b5a06d42c183ad0ba2108415a806b12c20ac425183b50ef605fc4648007128e24846ba894f1f1e23a413780970bae2d4c512806304f901ae15a806b0ea6156c4a3406b856a1dec4a385831aea156c0bf894f0eaa232432a87af0a6201aa060c8ff0b5a06d42c1818f12de0ad40c88947036e25842ad87510eaa353c3d78695064203020dbc2b5128e12941cd85ad076a1f8c2838dec831f00b42e8818f056a23fc0db89410546258a0dbcf8b156e252445f87a4805b00b433f84a311fe06d41d685d108420ad45ce8b990372244406484c302fe06dc3f141b9856a19fc04c402d875a1744210802d00de0ad20dbc39b0b5a160c3a987570f321e7c1db8e4b041e03020dac40511fd06ce7a287cd1a9e032606488e90a0e2802064c1b305a603240a088c90996357c47f40c98b5616f40648db8836723ec17e82a91219064654784c3126d032617b8303119205e447d4053921a1614138864700a603243208301036623a2029c53b120e014c29586470b0a09c42d58db7033e064412d8db90fc61c6c10981f511f5064602985330a7614ac3238271041a17443468907121206446db8e5b034207742aa87ad05ee15e447483a3131e2e52029c05304b606d2029c2710ba21a343538003041a014c17a8dfd0342336a0dac2e3121d014e145820d0ba21a343538053121e0b8c73e857883670b5c48788fb0b0a09c4323864105ee0b742c282710c8e08d43d487851afe23c20d7c6c10351055e2208157168906ae17e8c02834f09dc0fc830c83471b1c3df84f88343243416188f0833723cc46b8c2b12510646173818f8d5a3622029c5d104e2014a055c2b501560f82065c6471d863b8c27c40638caa305c78a8063164e0d0c23e88611f0503262d580c88187160406580c30f4e136c7c3418d8c0217f465041118246) (q (ReplayFast.packedGroup 6 0x153448f806900e2005448a40719f1e27ac2a683d90cfa01c2036c07305860a5403482b5090a01b2039c0690d4a350c2a689028003000415a406d8d4a350c16489de800312c4036803f00d200544f482c3050e19ac14a854d0c5e17447c488e91f1e1234481864b085a068c0008b63174a19fc36686e9173e109c26d8b9080db01a42a6806d13d20b0c143866b052a18bc228864b085a12340d182c916c501b64818f4b121501a615a854d00d2244401f82950a9a01b433e814101de357c47481250cfe359c615819b11b60a8c46c406d8c8e00fc2a683ff1aaa1efc6a78a0104ca23a2034c2b50a9a01b403483ff044623ea034c06d056a153433e8069122e244c1518d5f122901a62a6806880e301ac016864280df25140168a5080db1534488406b805a24a2034c43d120101962a681a080c305740b08bfc80af175402b405b80de09d433f830680b31a6c04e86ac80ab171c1d280518402016c07c404d818224d201bc201006e03e2025c23b0569011629c814a808712fc15740418a9a241a01fc071009100e6354800480672444029890a80630bcc002402f84b62442014c0bb016e082a013cedb019100961648ce8804709f4001801f91d20134049401982c201b2006c0d3010d002e1f9852702ee16c2004c5b1114d00160028d07056a13546844005800a33fc15a84d71a11001600584ff091a11441c9800b1872001462a8497027e336c00481830f39002e68482b509ae135467f87651a0d00260048d08800b342400281391a120ad426b818119fd00260b08c6e800b029c6834001807e00045978005164203940058b79001a00e4376800916e2012c271801907b20d645ba8b7f0046157c585401989ca139c0008b2f000a2c84072801f00821acc371800b16f200245b8804b071a162c585815700ee2df458c83c116d5002e025800b00322c640048b7104ce0f045be82b509a22dfa005c02516ea002c5858001165e001459080e5003e010427384e509c60f645bf845d06b61d1c3598079166900660008b2f003e001459080e500162c2c0128b7516fe03141f28018804b009c0048b710656002c585804b16fe008c589845100022cbc6cf83ad004a05bc59a4027801603345854025800a2c840008b2f0f421bb47108b2b1669006602080188047000459780051642039400f804b00820f641f88b19018a006603b81710031002e0048b7100960d14011804b00122cc45b84005800a04f40c0804a800b012c0048b7100022cbc0028b79001a009c585802516fa22645ba837700161d143b680550911009e006804b00122dc40008b2f0abe2dd459a837701fe002a012c025099e2dfa012c00d00022cbc01f80cd02aa044200fc00916e2012c0188b2100662cfc0178b0b003e2de406f83c509c621ac1c68001165e157c051848717162dd407b84791702116c5ae865b1141007e06f838d027a028c039400d80020034597401989ce13942dd400b89ca138c22d835680131394270800900162de41be834100322ddc26e89e9151d00660058b7900022cbc2718b3501d200fc00c801f16e900664af83f70031007e00f800900162de427284e106fa0cfc1d68341087e2df401f8001165e2cd407480350082001427383db070e15b458c8423161618fc03f80e102921acc3588b4f0dae1afc365875b04d20a7200fc00900162de427284e106fa0cfc1d6803f00022cbc59a80e909c60f641ac8b7507b62c645bf84591015002e01f801f16ee0e4c0058e6b16b9002e0058b2101b20004597802516fa11141104025803e2ddc00484e509c200941d683c707760cfc1bf8b8106460c7c5a78b6d01ea0512012c01f16ee0c8c0148b4e803f1394270800906f60cfc1d98b0b00162c8401a83ad00022cbc0728041000a139c2728b111632058c5d380a100ea2cd435981470dfe1b5c057400b8012001427284e1027a002c5c0837f067e0eb40138b5d03022ddc1d980d51616041476f80610992009400f8295054e083405088ef167e061c034865703862d22014c0651709009e0058b8103b61384272800906fe0cfc1d6813d006a0004597804109ce041459a80e303022ddc1d980bf16161acc588807f1631002e09e800b03022dda005c02716ea1384272800900160cfc1d6813d00022cbc1d98b0b166a2c440ad8b1907be2ca2013c13d1b060182005c05906f60dcc5bb8b7500022cbc013813d02162d3c0058b19024e010a005c13d02162d3c1cb8001165e00a4095857316ba002c5a4402989ce138c06f8b0b00522d2411f85e3037500a628e8029083e0202014c36900522cb201fc001165e009e0ad8b348033116c294400d88b22dfa004c035166a1cec3758001165e010400284e709ca03a4358807f00f22c64585857d02b20432000cb7f0002006426b84d516ee2de41c98494800314e45908019001200045b884e509c61384228811502262dfc26b84d516ee2de45c2805116ea01141b985710e8e1d1439e833f075a01945cd8b4f170207640064019966a00045b8802716f20df400c8b210886047c7af8534803300045b8802716f20df4004800509c63db4228803f163205cc5b6806b16ea00642b8406b9eda361404d859f053e0c7c5ae403f9eda11445bf800116e2009c5bc837d0012056401a800509ce1394270803f018e361414a809b00d62dd4238846f0b3e) (ReplayFast.packedGroup 6 0x6b4009852b19ce010200ac035002a240c025804d0d3223ec47485bf121a23fc25e8901094e0464117801e809b350c00a80691206121447f84bd1b2d012e474803f0b7e3a2c48188fb049a007c2538900803f01b43b4890d002a23fc4848485097a0d44480400f80aa003c00f85bf00a2013200fc055001e00a447d804b11d2007c13e8caa80ab00a401c400f805200e417b802911f60144474805d121a003c135886311e1013615a803f11f623a417c8029002a3a2c026890280a3012c188803e809700fc7b080150095013667a84bd11fd012e15a89030052243447f8485097a12346814047894e236a007c8e905f2234c010805d121a163c1358a130c52003c1428324808b001c01f403d8b8616640fc851309ea069a005c6c50015000600080568073000401c403b80022a2a01bc001007900d600086c880670004354403180021aba015c0010d5500a600082f2804b00044b6402380022392010c001121d0076000897080370004178401380020ad448784ab11f9004600082f4801700c4000c54d0026240c15a8001003a0044346800b0cfa10842a4801b0986158200ec2b5030a004c00882b500021a34005801d0986253433e84210096158200ec011001624d200dc01100021a34005804d1245004e00880010d1a1ab415a84bf08a2153424680ab1a7d004600d800105fa0ad401f81590026007414a801100f6191c31689e90a9a240c25f842d1d86032c1d487e1058e0b143b0876b08c236042318f5106f20b4401a832d0512043437881891a91004615a8011030a251a008c2b5002600440c280aa80230074009854d0022240c4b2802111b5004601182b50002128c25c801114a100862a6801b00020bf415a802309861df43ef87290fc21e143b585b700262bac00581f50356063416a8a510b4e183425c852b08be35cc1a780210f75008e15a800b030a24ba00ec54d0026006c000801d0a9a23c40128946803b007401280fc8043186c5a6401d85fa28941c889028027006c000800b0cfa004c00e854d11e2009452d8191126e059c0d588e911aa09dc16484e8803b002c0148a610036002c00082b50cfa008c010801d00021a3400d801300160ad433e82cd0946008c010802905a600ac17e8a67034a0cec0478a69062a195c1298cf08057002c53540298016000415a801b0cfa1a3400982cd0946008c01082fd0ba2130c2db84030efa06143f1828d1202141c3a987570546033c2ad8a3708fe25841a784750a723ac2009c67d00360ad4000800b00260bac0108023830a23f2010c09b05fa00844e48d5d02420e643db844f14d100860d5818511a9004e33e801b00020bf415a82d30b2a002c2a688f105da00941438a5b128e064449b8153094a02342db8403073623a43a9875700c60f9c15b85c30b6609dc0fc80a9069e258412f863d0496004a00dc54d013e01d44788025007e165401588e90002002c0c887230fc21dac00d88f1004a0004005819101de04940d082c919bd006e03a88f1004a251c00589370002064415a80ab129e0ae41a8892912ce12e41d080fb0481000615a854d00022442009c5090a1e152c77740018026002c00088eb0842019c7a58b0d120602ac7b188fe8003004c01f800700161a9421082d90d3a0efc25c8d71093200ec30d853111d2007c13782eb123e2a8c00088f08027004c005801b00de008401289e901fa026c0118935051a249c2808903091a0752011c02d11f900860358aa2803712e433e804680271a947a585ec80173a6c6af848d056a002c340867f0d06006c03984b9074a35a413a861b002615ec2e0834901e61894024401384ea043c787801306320bfc0104013874a00da005c01b00e6008c0098d5f091a002c29c801b00e605b4082813b062e05940a684728047002c0b68108801701dc039801b0052002c0198045004605ea022c3a50b2a3a6c00d80730972026c0928687008a147c4ac831b05fe1122022c76309dd00ce35684fe80173a6c15a801b119200a46af80ab1206130463b8d3f02be11ec33d800a8053016c15a40219a26135468a401b80e6008401180fd00360bac15a818500662352010ce9b00361a0c1d285c100a20e9405a80231d3603f400d82eb0cfe01e415a8073038a0c540c28d1511d2235448884d5089a344c750827a80370ad40c2800500463a6c07e809b00e60e9433d86ad0ba21704146857b0036008479c8ba11abe015420e8332804301e401180fd0b1200a40108195033a2f94140402980f216241d2802301fa00a46ae81750d16011200dc07300361ab203cc02300ea03f203bcd5f091901d61738124804700fc01180251546153403a88e9004a165400a853700ee2484143843b1abe16f203bc02512dd01d614a83a512b2099417680150a9a0ad40128d5f120602ac246896f097e340a011c295074a1744039803f0a9a0ad4011895904ca0bb403b8d711abe09c427b8075120501de79c8ba1070e0e944ac82b505da35c46af83491c0e123c075402380e615342e888e90046244406487df0e5228bc47d4023874a0494174849d0cfe008a03ac8e7057a236a039c015007d01c62e98311049a0972036c7290d6e0244300867280d306144864025807e01a400382c300020a542a682b500da240c246848500e2245425e802480e300fc00a806880db01b40008295007e))) (q (ReplayFast.packedGroup 4 0xd676e82c9000e01940198c6c805b022c1f68b828033009c2a680311dba0b24032800702b20b4c15a803318da30d45ff80e700fe050c37d86db17fe31b40ba84d5003233ac0278ce2804f3b7416480650062012401a80491dba0b2403281fd010a009c0198059004600b46f183a5011100d6030816917e100c601f8031000e00ca018cedd0592019467640258366009200ec96f14520072017c0450005007e00f8100805b0344080402b843e0402014c5a50201009e2e8803080471664080401f8b82035c01d401b856a011c0114015830a000a009c4d719d90046014829b0021003e2a6800280170044002400380420ad4001800b1219000e01f800f0006242c038800312160054189804a8007000c2e880310131000e2c0800f11f6006c474800300260bf417180270956296a009c92d006e00b475f83a500fa1f4c4b187851abe240c02f896e800723ec00d88e90026000a00dc58107a6203c40980c280270e842c08d4d0946009c488400391f6003c2e8802b0b9e240c0018043005e3452001ca3904560e842e8802b000a160417b8225000624440f98291128612dc497400b801e23ec01c8033005e006c48882e30c8e242c009803f001623a42dc8def1201002e2cc81f90a22002c28985c90165004e019831503f200f4288800b033e) (q (ReplayFast.packedGroup 3 0xc00380050862007c077812511fe128c00885b7098619142484007800e2442002c021000601144888005005e0cc2002c00b00090026004800e8017000c02981b311e20b9402e4007807e0ad400380148013002c000c009000205e2004c031009205ac0188edd00ca0b24000804902c231a2000cedd059201940048d850002029402440019dba00c400380090592019415a803309aa0004675400985ee3b7403280310a9a23c401380070616005c00c8009003a16bc012862f014e1592004c0351dba0b240ac806503fa08340118013001200b40158029186a2f4c0068f188027001c76e82c900ca0ad4019801319c9) (ReplayFast.packedGroup 2 0xa9a008401f8003000e001415a8001001a12fc004801b11c6007c1d388d88013163c05882b5000e003425f800b00061a340198009051616f473e88e90b7239b2006c007056a002c00180010b7a001454288dd0c52163c442801f1261002e15a80030016000402e400b841a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21389 : (runProg 6 (evenMask 217) (s21389,get4 s21389 0) p21389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h77 h78 h91 h96 h106 h109 h111 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s21389 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4027 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1062 117),(R Z5251 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,(R Z6992 u30 30),Z2030,Z2030⟩,(R u57 Z2918 57)⟩,⟨⟨(R u1 Z188 1),Z4414,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R Z1233 u96 96),(R (R Z5476 u27 27) u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2243,(R Z7502 u30 30),Z2243,Z2243⟩,Z3203⟩,⟨⟨Z464,(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),Z464,Z464⟩,⟨(R u32 Z1562 32),(R (R Z5840 u112 112) u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2601,(R Z7759 u30 30),Z2601,Z2601⟩,Z3471⟩,⟨⟨(R u32 (R u16 Z770 16) 32),(R (R Z4954 u27 27) u91 91),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨(R u4 Z1837 4),(R Z6561 u30 30),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2755 53),Z3775⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4142,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R (R Z5321 u27 27) u91 91),Z1114,Z1114⟩,⟨(R Z2077 u112 112),(R Z7094 u64 64),(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z276 u78 78),(R Z4609 u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1322,(R (R Z5501 u27 27) u91 91),Z1322,Z1322⟩,⟨(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R (R Z7631 u64 64) u111 111),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125)⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R u4 Z548 4),(R (R Z4823 u78 78) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z6129 u30 30),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2660,(R Z7811 u64 64),Z2660,Z2660⟩,Z3540⟩,⟨⟨Z879,(R Z5002 u106 106),Z879,Z879⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6674,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R u117 Z2787 117),Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4258,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1151,(R (R Z5422 u27 27) u91 91),Z1151,Z1151⟩,⟨Z2149,(R Z7166 u64 64),Z2149,Z2149⟩,(R u121 Z2981 121)⟩,⟨⟨Z330,(R Z4711 u124 124),Z330,Z330⟩,⟨(R u32 Z1405 32),Z5661,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2408,Z7673,Z2408,Z2408⟩,Z3352⟩,⟨⟨Z602,(R (R Z4862 u78 78) u106 106),Z602,Z602⟩,⟨Z1736,(R Z6362 u30 30),Z1736,Z1736⟩,⟨Z2681,(R Z7848 u64 64),Z2681,Z2681⟩,Z3639⟩,⟨⟨Z966,(R (R Z5058 u27 27) u91 91),Z966,Z966⟩,⟨Z1961,(R Z6773 u77 77),Z1961,Z1961⟩,(R u117 Z2835 117),Z3859⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4342 u27 27) u91 91) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1179,(R (R (R Z5454 u27 27) u91 91) u106 106),Z1179,Z1179⟩,⟨Z2212,(R (R Z7291 u64 64) u111 111),Z2212,Z2212⟩,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z379 68),(R Z4764 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1498 u77 77) u125 125),Z5745,(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7708,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3412⟩,⟨⟨(R u16 Z709 16),(R (R Z4891 u78 78) u124 124),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨Z1802,Z6510,Z1802,Z1802⟩,(R u53 Z2728 53),Z3710⟩,⟨⟨(R u68 Z1004 68),(R (R Z5175 u112 112) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1986,(R Z6877 u64 64),Z1986,Z1986⟩,Z2893,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4038 u78 78) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1069 117),Z5263,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2035,(R Z7015 u64 64),Z2035,Z2035⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z213 65),Z4531,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1254 57),(R (R (R Z5488 u27 27) u91 91) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2264,Z7514,Z2264,Z2264⟩,(R Z3207 u125 125)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4808 u27 27) u78 78) u91 91),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1569,Z5986,Z1569,Z1569⟩,⟨Z2608,(R (R (R Z7767 u30 30) u64 64) u111 111),Z2608,Z2608⟩,Z3491⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R (R Z4959 u27 27) u91 91) u112 112),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u68 Z1853 68),Z6610,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2759 53),Z3782⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4166,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1119,(R Z5333 u112 112),Z1119,Z1119⟩,⟨(R Z2082 u112 112),(R Z7117 u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u57 Z2947 57)⟩,⟨⟨Z281,(R Z4651 u112 112),Z281,Z281⟩,⟨Z1329,(R (R (R Z5507 u27 27) u91 91) u124 124),Z1329,Z1329⟩,⟨Z2361,(R Z7642 u64 64),Z2361,Z2361⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4846 u78 78) u124 124),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u1 Z1663 1),Z6150,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z7833,Z2665,Z2665⟩,Z3591⟩,⟨⟨Z888,(R Z5009 u124 124),Z888,Z888⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6694,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u53 Z2807 53),Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4286 u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1157,(R (R (R Z5428 u27 27) u91 91) u124 124),Z1157,Z1157⟩,⟨Z2159,(R Z7179 u77 77),Z2159,Z2159⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4736 u27 27) u78 78) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5687 u112 112),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2418,Z7680,Z2418,Z2418⟩,Z3359⟩,⟨⟨(R u16 Z654 16),(R (R Z4867 u78 78) u106 106),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R Z1762 u106 106),(R Z6409 u30 30),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2699,Z3645⟩,⟨⟨(R u4 Z973 4),(R (R Z5091 u27 27) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1965,Z6823,Z1965,Z1965⟩,(R u117 Z2845 117),Z3866⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4348 u27 27) u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1183,(R (R Z5459 u27 27) u91 91),Z1183,Z1183⟩,⟨Z2223,(R Z7344 u77 77),Z2223,Z2223⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1535,(R Z5756 u106 106),Z1535,Z1535⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7724 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3420⟩,⟨⟨(R u16 Z714 16),(R Z4897 u78 78),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1814,Z6526,Z1814,Z1814⟩,(R u53 Z2736 53),Z3718⟩,⟨⟨(R u68 Z1012 68),(R Z5201 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2001,(R Z6900 u64 64),Z2001,Z2001⟩,Z2902,(R Z3947 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4046 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R Z5278 u112 112),Z1088,Z1088⟩,⟨Z2047,(R Z7030 u64 64),Z2047,Z2047⟩,(R u121 Z2930 121)⟩,⟨⟨Z244,(R Z4566 u106 106),Z244,Z244⟩,⟨(R u121 Z1279 121),(R (R (R Z5492 u27 27) u91 91) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z7556 u64 64),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z518 u27 27),(R (R (R Z4812 u27 27) u78 78) u91 91),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1599,Z6010,Z1599,Z1599⟩,⟨Z2613,(R Z7788 u111 111),Z2613,Z2613⟩,Z3503⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4963 u27 27) u91 91) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1860 68),Z6653,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2763 53),Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4194 u27 27) u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1125,(R Z5383 u112 112),Z1125,Z1125⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7124,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u57 Z2951 57)⟩,⟨⟨Z310,Z4674,Z310,Z310⟩,⟨Z1334,(R Z5535 u112 112),Z1334,Z1334⟩,⟨Z2365,(R Z7647 u30 30),Z2365,Z2365⟩,Z3317⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4850 u78 78),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u65 Z1698 65),(R Z6246 u77 77),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,(R Z7837 u111 111),Z2670,Z2670⟩,Z3613⟩,⟨⟨Z914,(R Z5016 u106 106),Z914,Z914⟩,⟨Z1933,Z6734,Z1933,Z1933⟩,(R u53 Z2817 53),Z3832⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4303 u124 124),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1164,(R (R (R Z5444 u27 27) u91 91) u106 106),Z1164,Z1164⟩,⟨Z2189,(R Z7245 u111 111),Z2189,Z2189⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z347 4),(R Z4749 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5692 u112 112),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u16 Z2458 16),(R (R Z7686 u64 64) u111 111),(R u16 Z2458 16),(R u16 Z2458 16)⟩,Z3376⟩,⟨⟨(R u16 Z663 16),(R (R Z4883 u78 78) u112 112),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1782,(R Z6454 u30 30),Z1782,Z1782⟩,(R Z2714 u124 124),Z3671⟩,⟨⟨(R u4 Z982 4),(R (R Z5096 u27 27) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1971,Z6835,Z1971,Z1971⟩,Z2859,Z3875⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4358 u27 27) u91 91) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1197 32),(R (R (R (R Z5466 u27 27) u91 91) u106 106) u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2235,(R (R Z7367 u77 77) u111 111),Z2235,Z2235⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5776 u106 106) u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2560,(R Z7733 u30 30),Z2560,Z2560⟩,Z3427⟩,⟨⟨Z723,(R Z4903 u78 78),Z723,Z723⟩,⟨Z1818,(R Z6537 u30 30),Z1818,Z1818⟩,(R u117 Z2742 117),Z3729⟩,⟨⟨Z1023,(R (R Z5213 u27 27) u91 91),Z1023,Z1023⟩,⟨Z2010,(R Z6921 u77 77),Z2010,Z2010⟩,Z2906,(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4122,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,(R (R Z5313 u27 27) u91 91),Z1105,Z1105⟩,⟨Z2059,Z7042,Z2059,Z2059⟩,(R u121 Z2936 121)⟩,⟨⟨Z254,(R (R Z4579 u106 106) u124 124),Z254,Z254⟩,⟨(R Z1310 u30 30),(R (R (R Z5496 u27 27) u91 91) u124 124),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z7577 u64 64),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,Z3244⟩,⟨⟨Z541,(R (R Z4819 u78 78) u112 112),Z541,Z541⟩,⟨(R Z1603 u96 96),(R Z6061 u30 30),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2645,(R Z7807 u64 64),Z2645,Z2645⟩,Z3530⟩,⟨⟨(R u65 Z849 65),(R Z4995 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R Z6669 u64 64),Z1871,Z1871⟩,(R u117 Z2783 117),Z3800⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4234,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,(R Z5401 u112 112),Z1129,Z1129⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z7136 u30 30) u64 64),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u57 Z2955 57)⟩,⟨⟨Z323,Z4686,Z323,Z323⟩,⟨Z1338,(R (R Z5569 u112 112) u124 124),Z1338,Z1338⟩,⟨(R u109 Z2382 109),(R Z7659 u64 64),(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3337⟩,⟨⟨(R u68 Z581 68),(R Z4857 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1726,(R Z6278 u77 77),Z1726,Z1726⟩,⟨Z2675,(R Z7843 u111 111),Z2675,Z2675⟩,Z3620⟩,⟨⟨(R Z938 u27 27),(R Z5026 u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1949,Z6742,Z1949,Z1949⟩,(R u53 Z2821 53),Z3839⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4326 u27 27) u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1175,(R (R Z5449 u27 27) u91 91),Z1175,Z1175⟩,⟨Z2196,Z7278,Z2196,Z2196⟩,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R u68 Z366 68),(R Z4757 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1471 u30 30),(R Z5722 u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u16 Z2467 16),(R (R Z7694 u30 30) u111 111),(R u16 Z2467 16),(R u16 Z2467 16)⟩,Z3385⟩,⟨⟨Z705,(R (R Z4887 u78 78) u112 112),Z705,Z705⟩,⟨Z1790,Z6486,Z1790,Z1790⟩,(R u53 Z2721 53),Z3691⟩,⟨⟨(R u4 Z989 4),(R Z5128 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1977,(R (R Z6847 u30 30) u64 64),Z1977,Z1977⟩,(R Z2883 u64 64),Z3879⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4382 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1221,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1221,Z1221⟩,⟨Z2239,(R (R Z7391 u64 64) u77 77),Z2239,Z2239⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z453,(R Z4794 u78 78),Z453,Z453⟩,⟨(R u32 Z1555 32),(R Z5800 u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2585,(R (R Z7747 u30 30) u64 64),Z2585,Z2585⟩,Z3445⟩,⟨⟨(R (R Z757 u77 77) u111 111),Z4932,(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨(R u4 Z1828 4),(R Z6549 u30 30),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2748 117),Z3758⟩,⟨⟨(R u117 Z1053 117),(R (R (R Z5219 u27 27) u91 91) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2026,(R Z6970 u64 64),Z2026,Z2026⟩,Z2910,(R Z4002 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4030 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1064 117),(R Z5258 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2032,(R (R Z7000 u30 30) u64 64),Z2032,Z2032⟩,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z202 65),(R Z4486 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1234 u96 96),(R (R Z5477 u27 27) u91 91),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2245,Z7503,Z2245,Z2245⟩,Z3204⟩,⟨⟨Z466,(R (R (R Z4804 u27 27) u78 78) u91 91),Z466,Z466⟩,⟨(R u32 Z1563 32),(R Z5852 u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2602,(R (R Z7760 u30 30) u111 111),Z2602,Z2602⟩,Z3472⟩,⟨⟨(R u32 (R u16 Z772 16) 32),(R (R Z4955 u27 27) u91 91),(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨(R u4 Z1838 4),(R Z6562 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2756 53),Z3776⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4150 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1116,(R (R Z5322 u27 27) u91 91),Z1116,Z1116⟩,⟨(R Z2078 u112 112),Z7107,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 Z2944 121)⟩,⟨⟨Z277,(R Z4611 u124 124),Z277,Z277⟩,⟨Z1325,(R (R (R Z5503 u27 27) u91 91) u124 124),Z1325,Z1325⟩,⟨Z2348,(R Z7633 u30 30),Z2348,Z2348⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4838 u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z6130 u30 30),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2661,(R Z7822 u64 64),Z2661,Z2661⟩,Z3563⟩,⟨⟨Z882,Z5003,Z882,Z882⟩,⟨(R u117 Z1909 117),Z6682,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2788 117),Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4266,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1153,(R (R (R Z5424 u27 27) u91 91) u112 112),Z1153,Z1153⟩,⟨Z2151,(R (R Z7171 u64 64) u111 111),Z2151,Z2151⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z333,(R Z4722 u124 124),Z333,Z333⟩,⟨(R u32 Z1407 32),Z5662,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2409,(R Z7677 u64 64),Z2409,Z2409⟩,Z3353⟩,⟨⟨Z620,(R (R Z4863 u78 78) u106 106),Z620,Z620⟩,⟨Z1741,Z6382,Z1741,Z1741⟩,⟨Z2689,(R (R Z7850 u64 64) u111 111),Z2689,Z2689⟩,Z3641⟩,⟨⟨(R Z967 u91 91),Z5062,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1962,Z6795,Z1962,Z1962⟩,(R u117 Z2836 117),Z3860⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4343 u27 27) u91 91) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1180,(R (R Z5455 u27 27) u91 91),Z1180,Z1180⟩,⟨Z2213,(R Z7292 u64 64),Z2213,Z2213⟩,(R Z3077 u64 64)⟩,⟨⟨Z387,(R (R Z4765 u78 78) u124 124),Z387,Z387⟩,⟨(R (R Z1499 u77 77) u125 125),Z5746,(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7717 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3413⟩,⟨⟨(R u16 Z710 16),(R Z4893 u78 78),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1803,Z6513,Z1803,Z1803⟩,(R u53 Z2729 53),Z3712⟩,⟨⟨(R u68 Z1006 68),(R Z5177 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1992,(R Z6880 u64 64),Z1992,Z1992⟩,Z2895,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4039 u78 78) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1070,Z5266,Z1070,Z1070⟩,⟨Z2038,(R Z7021 u64 64),Z2038,Z2038⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z214 65),Z4547,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5489 u27 27) u91 91) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2267,Z7518,Z2267,Z2267⟩,(R Z3209 u125 125)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z4809 u27 27) u78 78) u91 91),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1593,(R Z5989 u30 30),Z1593,Z1593⟩,⟨Z2609,(R Z7779 u111 111),Z2609,Z2609⟩,Z3495⟩,⟨⟨(R u16 Z780 16),(R (R Z4960 u27 27) u91 91),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u68 Z1854 68),Z6622,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2760 53),Z3784⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4174,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1121,(R Z5356 u112 112),Z1121,Z1121⟩,⟨Z2083,(R Z7118 u30 30),Z2083,Z2083⟩,(R u57 Z2948 57)⟩,⟨⟨Z301,(R Z4654 u112 112),Z301,Z301⟩,⟨Z1330,Z5521,Z1330,Z1330⟩,⟨Z2362,(R Z7643 u30 30),Z2362,Z2362⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u4 Z560 4),(R Z4847 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1689 65),Z6162,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,(R Z7834 u111 111),Z2666,Z2666⟩,Z3593⟩,⟨⟨Z903,Z5010,Z903,Z903⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z6706 u64 64) u111 111),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u53 Z2808 53),Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4290,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1158,(R (R Z5429 u27 27) u91 91),Z1158,Z1158⟩,⟨Z2160,(R (R Z7185 u77 77) u111 111),Z2160,Z2160⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z341 4),(R Z4740 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5689 u112 112),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2421,(R Z7681 u64 64),Z2421,Z2421⟩,Z3372⟩,⟨⟨(R u16 Z656 16),(R (R Z4869 u78 78) u112 112),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨(R Z1763 u106 106),Z6426,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2704,Z3647⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5092 u27 27) u91 91) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1966,(R Z6828 u64 64),Z1966,Z1966⟩,(R u117 Z2846 117),Z3868⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4349 u27 27) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1184 32),(R (R (R Z5461 u27 27) u91 91) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2224,(R (R Z7350 u77 77) u111 111),Z2224,Z2224⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z4777 u78 78) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1544,(R (R Z5758 u106 106) u124 124),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7726 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3422⟩,⟨⟨(R u16 Z715 16),(R (R Z4898 u78 78) u124 124),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨Z1815,(R Z6530 u64 64),Z1815,Z1815⟩,(R u117 Z2737 117),Z3719⟩,⟨⟨(R u68 Z1013 68),(R (R Z5208 u27 27) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2004,(R Z6901 u77 77),Z2004,Z2004⟩,Z2903,(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4047 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1098 u30 30),(R Z5292 u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2052,(R Z7033 u64 64),Z2052,Z2052⟩,(R u121 Z2932 121)⟩,⟨⟨Z248,(R Z4567 u106 106),Z248,Z248⟩,⟨(R u121 Z1280 121),(R (R (R Z5493 u27 27) u91 91) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7558 u111 111),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R Z3234 u64 64)⟩,⟨⟨Z526,(R Z4814 u78 78),Z526,Z526⟩,⟨(R (R Z1600 u91 91) u96 96),Z6014,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2623,(R Z7790 u64 64),Z2623,Z2623⟩,Z3505⟩,⟨⟨(R u65 Z840 65),(R (R Z4964 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1862 68),Z6654,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2780 117),Z3793⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4196 u27 27) u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1126,(R Z5397 u112 112),Z1126,Z1126⟩,⟨(R u121 Z2123 121),Z7126,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2952 57)⟩,⟨⟨Z315,Z4678,Z315,Z315⟩,⟨Z1335,(R Z5539 u124 124),Z1335,Z1335⟩,⟨Z2366,(R (R Z7649 u30 30) u111 111),Z2366,Z2366⟩,Z3319⟩,⟨⟨(R u4 Z566 4),(R (R Z4852 u78 78) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1700 65),(R Z6250 u77 77),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,(R Z7839 u64 64),Z2671,Z2671⟩,Z3614⟩,⟨⟨Z916,(R (R Z5018 u106 106) u124 124),Z916,Z916⟩,⟨Z1937,Z6736,Z1937,Z1937⟩,(R u53 Z2818 53),Z3833⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4306,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1165,(R (R Z5445 u27 27) u91 91),Z1165,Z1165⟩,⟨Z2190,(R Z7247 u64 64),Z2190,Z2190⟩,(R u121 Z3036 121)⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z4751 u78 78),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1447,Z5707,Z1447,Z1447⟩,⟨Z2459,(R Z7687 u64 64),Z2459,Z2459⟩,Z3378⟩,⟨⟨(R u16 Z665 16),(R (R Z4884 u78 78) u112 112),(R u16 Z665 16),(R u16 Z665 16)⟩,⟨Z1787,Z6469,Z1787,Z1787⟩,(R Z2716 u124 124),Z3675⟩,⟨⟨(R u4 Z984 4),(R (R Z5097 u27 27) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1973,(R Z6838 u64 64),Z1973,Z1973⟩,Z2878,Z3876⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4361 u27 27) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1200 32),(R (R (R Z5467 u27 27) u91 91) u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2236 u111 111),(R Z7383 u77 77),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4787 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5780 u106 106) u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2576,(R Z7736 u30 30),Z2576,Z2576⟩,Z3428⟩,⟨⟨Z748,(R Z4914 u112 112),Z748,Z748⟩,⟨(R u4 Z1822 4),(R Z6538 u30 30),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2744 117),Z3732⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z5215 u27 27) u91 91) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2013,(R (R Z6929 u77 77) u111 111),Z2013,Z2013⟩,Z2907,(R (R (R Z3990 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4126,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1108,(R (R (R Z5317 u27 27) u91 91) u106 106),Z1108,Z1108⟩,⟨Z2060,(R (R Z7058 u30 30) u77 77),Z2060,Z2060⟩,(R u121 Z2937 121)⟩,⟨⟨Z264,(R Z4583 u106 106),Z264,Z264⟩,⟨(R Z1311 u30 30),(R (R Z5497 u27 27) u91 91),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),Z7618,(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125)⟩,Z3246⟩,⟨⟨(R Z543 u91 91),(R Z4820 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6062 u30 30),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2648,Z7808,Z2648,Z2648⟩,Z3531⟩,⟨⟨(R u65 Z851 65),Z4997,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1874 53),(R Z6670 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2784 117),Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4238,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1132,(R (R Z5419 u27 27) u91 91),Z1132,Z1132⟩,⟨Z2138,(R Z7151 u64 64),Z2138,Z2138⟩,(R u57 Z2956 57)⟩,⟨⟨Z327,Z4694,Z327,Z327⟩,⟨Z1339,Z5657,Z1339,Z1339⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z7663,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,Z3339⟩,⟨⟨(R u68 Z586 68),(R Z4858 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1729,(R Z6286 u77 77),Z1729,Z1729⟩,⟨Z2677,Z7844,Z2677,Z2677⟩,Z3632⟩,⟨⟨Z940,(R (R Z5039 u112 112) u124 124),Z940,Z940⟩,⟨Z1952,Z6746,Z1952,Z1952⟩,(R u53 Z2822 53),Z3841⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4330 u27 27) u91 91) u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1176,(R (R (R Z5451 u27 27) u91 91) u124 124),Z1176,Z1176⟩,⟨Z2198,(R Z7282 u64 64),Z2198,Z2198⟩,Z3072⟩,⟨⟨(R u68 Z367 68),(R (R Z4758 u78 78) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1475,(R Z5732 u112 112),Z1475,Z1475⟩,⟨(R u16 Z2469 16),(R (R Z7696 u30 30) u64 64),(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3386⟩,⟨⟨(R u16 Z706 16),(R (R Z4888 u78 78) u112 112),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1791,(R Z6490 u64 64),Z1791,Z1791⟩,(R u53 Z2722 53),Z3692⟩,⟨⟨(R u4 Z990 4),(R Z5131 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1981,Z6869,Z1981,Z1981⟩,(R Z2884 u64 64),Z3880⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4398,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1229 u96 96),(R (R (R Z5472 u27 27) u91 91) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2240 u111 111),(R (R (R Z7396 u64 64) u77 77) u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3198⟩,⟨⟨Z459,(R (R (R Z4799 u27 27) u78 78) u91 91),Z459,Z459⟩,⟨(R u32 Z1556 32),(R Z5804 u124 124),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2598,(R Z7754 u30 30),Z2598,Z2598⟩,Z3446⟩,⟨⟨(R u32 (R u16 Z761 16) 32),(R Z4934 u124 124),(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨(R u4 Z1831 4),(R Z6550 u30 30),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2751 117),Z3761⟩,⟨⟨(R u117 Z1056 117),(R (R Z5220 u27 27) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2027 u111 111),(R Z6981 u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z2911,(R (R Z4010 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4031 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1065 117),Z5259,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2033,(R Z7006 u111 111),Z2033,Z2033⟩,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z207 65),(R Z4488 u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1235,(R (R (R Z5478 u27 27) u91 91) u124 124),Z1235,Z1235⟩,⟨Z2248,(R Z7511 u64 64),Z2248,Z2248⟩,(R Z3205 u125 125)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R (R Z4806 u27 27) u78 78) u91 91) u112 112),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1567,Z5856,Z1567,Z1567⟩,⟨Z2606,(R Z7761 u30 30),Z2606,Z2606⟩,Z3488⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R (R (R Z4956 u27 27) u91 91) u106 106),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨(R u68 Z1848 68),(R (R Z6565 u30 30) u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2757 53),Z3778⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4162 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1117,(R (R (R Z5324 u27 27) u91 91) u124 124),Z1117,Z1117⟩,⟨(R Z2080 u112 112),(R Z7108 u30 30),(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R (R u121 Z2945 121) u125 125)⟩,⟨⟨(R Z279 u78 78),Z4615,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1326,(R (R Z5504 u27 27) u91 91),Z1326,Z1326⟩,⟨Z2359,Z7635,Z2359,Z2359⟩,Z3292⟩,⟨⟨(R u4 Z554 4),(R (R Z4842 u78 78) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6138,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2662,(R Z7826 u64 64),Z2662,Z2662⟩,Z3566⟩,⟨⟨Z885,(R Z5005 u112 112),Z885,Z885⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6685 u64 64),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u117 Z2789 117),Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4274 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1155,(R (R Z5425 u27 27) u91 91),Z1155,Z1155⟩,⟨Z2154,(R Z7172 u64 64),Z2154,Z2154⟩,Z2999⟩,⟨⟨(R u4 Z335 4),(R Z4733 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1412 32),(R (R Z5665 u106 106) u112 112),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2410,Z7678,Z2410,Z2410⟩,Z3355⟩,⟨⟨(R Z621 u45 45),(R (R Z4864 u78 78) u106 106),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1760 u106 106),(R Z6398 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2690,(R (R Z7852 u64 64) u111 111),Z2690,Z2690⟩,Z3642⟩,⟨⟨(R Z968 u91 91),(R (R Z5073 u27 27) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1963,(R Z6805 u64 64),Z1963,Z1963⟩,(R u117 Z2843 117),Z3861⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4344 u27 27) u91 91) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1181,(R (R (R Z5457 u27 27) u91 91) u112 112),Z1181,Z1181⟩,⟨Z2217,(R (R Z7342 u64 64) u77 77),Z2217,Z2217⟩,(R Z3078 u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4766 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1531,Z5748,Z1531,Z1531⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7722 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3417⟩,⟨⟨(R u16 Z711 16),(R Z4894 u78 78),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1808,Z6514,Z1808,Z1808⟩,(R u53 Z2732 53),Z3713⟩,⟨⟨(R u68 Z1008 68),(R Z5187 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1995,(R (R Z6882 u64 64) u111 111),Z1995,Z1995⟩,Z2899,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4042 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,(R (R Z5270 u106 106) u112 112),Z1076,Z1076⟩,⟨Z2042,(R Z7026 u64 64),Z2042,Z2042⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z225 u77 77),(R (R Z4562 u106 106) u112 112),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨(R u121 Z1270 121),(R (R (R Z5490 u27 27) u91 91) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z7521 u64 64),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,Z3211⟩,⟨⟨(R Z514 u27 27),(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1594,(R Z5990 u30 30),Z1594,Z1594⟩,⟨Z2610,(R Z7784 u111 111),Z2610,Z2610⟩,Z3498⟩,⟨⟨Z811,(R (R Z4961 u27 27) u91 91),Z811,Z811⟩,⟨(R u68 Z1857 68),(R Z6626 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2761 53),Z3786⟩⟩,⟨⟨⟨Z35,(R Z4178 u124 124),Z35,Z35⟩,⟨Z1123,(R Z5366 u112 112),Z1123,Z1123⟩,⟨(R u57 Z2086 57),Z7120,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2949 57)⟩,⟨⟨Z302,(R (R Z4663 u112 112) u124 124),Z302,Z302⟩,⟨Z1331,(R Z5525 u112 112),Z1331,Z1331⟩,⟨Z2363,(R Z7644 u30 30),Z2363,Z2363⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R u4 Z561 4),(R Z4848 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1692 65),(R Z6166 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,Z7835,Z2667,Z2667⟩,Z3594⟩,⟨⟨Z908,(R Z5012 u106 106),Z908,Z908⟩,⟨Z1924,(R Z6710 u64 64),Z1924,Z1924⟩,(R u53 Z2809 53),Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4298,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1160,(R (R Z5430 u27 27) u91 91),Z1160,Z1160⟩,⟨Z2161,(R (R Z7187 u64 64) u77 77),Z2161,Z2161⟩,(R u57 Z3010 57)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z4741 u78 78) u106 106),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5690 u112 112) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2423 u45 45),(R Z7682 u111 111),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3373⟩,⟨⟨Z657,(R Z4872 u78 78),Z657,Z657⟩,⟨(R Z1764 u106 106),Z6430,(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2705,Z3649⟩,⟨⟨(R u4 Z978 4),(R (R Z5093 u27 27) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1968,(R Z6829 u30 30),Z1968,Z1968⟩,(R u117 Z2847 117),Z3873⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4350 u27 27) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1190 32),(R (R Z5462 u27 27) u91 91),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2225,(R (R Z7352 u64 64) u77 77),Z2225,Z2225⟩,Z3158⟩,⟨⟨(R u65 Z421 65),(R Z4778 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R (R Z5771 u106 106) u112 112) u124 124),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7731 u64 64) u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3424⟩,⟨⟨Z716,(R (R Z4901 u78 78) u124 124),Z716,Z716⟩,⟨Z1816,(R Z6533 u30 30),Z1816,Z1816⟩,(R u117 Z2740 117),Z3725⟩,⟨⟨(R u68 Z1015 68),(R (R Z5210 u27 27) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2007,(R Z6914 u111 111),Z2007,Z2007⟩,Z2904,(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4062 u27 27) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1100 u30 30),(R Z5293 u112 112),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2053,(R (R Z7035 u64 64) u111 111),Z2053,Z2053⟩,(R u121 Z2933 121)⟩,⟨⟨Z249,(R Z4574 u106 106),Z249,Z249⟩,⟨Z1288,(R (R Z5494 u27 27) u91 91),Z1288,Z1288⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7560 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,(R Z3235 u64 64)⟩,⟨⟨Z532,(R Z4815 u78 78),Z532,Z532⟩,⟨(R (R Z1601 u91 91) u96 96),Z6022,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2634,(R (R Z7795 u64 64) u111 111),Z2634,Z2634⟩,Z3506⟩,⟨⟨(R u65 Z843 65),(R (R Z4965 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1863 68),Z6658,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2781 117),Z3794⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4214 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1127,(R Z5398 u112 112),Z1127,Z1127⟩,⟨(R u121 Z2125 121),(R Z7127 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2953 57)⟩,⟨⟨Z316,(R Z4682 u124 124),Z316,Z316⟩,⟨Z1336,(R (R Z5548 u106 106) u124 124),Z1336,Z1336⟩,⟨Z2367,(R Z7650 u30 30),Z2367,Z2367⟩,Z3325⟩,⟨⟨(R u68 Z574 68),(R Z4855 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1712,(R (R Z6253 u30 30) u77 77),Z1712,Z1712⟩,⟨Z2672,(R (R Z7841 u64 64) u111 111),Z2672,Z2672⟩,Z3615⟩,⟨⟨Z917,(R Z5022 u112 112),Z917,Z917⟩,⟨Z1945,(R Z6738 u30 30),Z1945,Z1945⟩,(R u53 Z2819 53),Z3835⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4314 u27 27) u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1169,(R (R (R Z5447 u27 27) u91 91) u112 112),Z1169,Z1169⟩,⟨Z2194,(R (R Z7256 u30 30) u64 64),Z2194,Z2194⟩,(R u121 Z3037 121)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R (R Z4753 u27 27) u78 78) u91 91),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R Z1469 u30 30),(R (R Z5710 u106 106) u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u16 Z2461 16),(R Z7691 u30 30),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3382⟩,⟨⟨(R u16 Z667 16),(R (R Z4885 u78 78) u112 112),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1788,Z6470,Z1788,Z1788⟩,(R Z2717 u124 124),Z3677⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5099 u27 27) u91 91) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1974,(R Z6839 u30 30),Z1974,Z1974⟩,(R Z2880 u64 64),Z3877⟩⟩,⟨⟨⟨Z175,(R (R Z4362 u27 27) u91 91),Z175,Z175⟩,⟨(R u32 Z1202 32),(R (R (R Z5468 u27 27) u91 91) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2237 u111 111),(R (R Z7387 u64 64) u77 77),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z436 u77 77),(R (R Z4792 u78 78) u112 112),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5796 u112 112),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2581,(R (R Z7738 u30 30) u111 111),Z2581,Z2581⟩,Z3430⟩,⟨⟨(R (R (R Z753 u77 77) u80 80) u111 111),Z4926,(R (R (R Z753 u77 77) u80 80) u111 111),(R (R (R Z753 u77 77) u80 80) u111 111)⟩,⟨(R u4 Z1825 4),(R Z6541 u30 30),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2745 117),Z3753⟩,⟨⟨(R u53 Z1032 53),(R (R Z5216 u27 27) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2024 u111 111),(R (R Z6931 u64 64) u77 77),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z2908,(R (R (R Z3992 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4130 u27 27) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1110,(R (R Z5318 u27 27) u91 91),Z1110,Z1110⟩,⟨Z2062,(R Z7062 u77 77),Z2062,Z2062⟩,(R u121 Z2938 121)⟩,⟨⟨Z270,(R Z4595 u112 112),Z270,Z270⟩,⟨Z1316,(R (R Z5498 u27 27) u91 91),Z1316,Z1316⟩,⟨(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R Z7622 u64 64),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125)⟩,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨(R Z544 u91 91),(R Z4821 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1611 32),(R Z6098 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2649,(R Z7809 u111 111),Z2649,Z2649⟩,Z3534⟩,⟨⟨(R u65 Z854 65),(R Z4999 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1877 53),(R Z6671 u64 64),(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u117 Z2785 117),Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4242 u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1134,(R (R Z5420 u27 27) u91 91),Z1134,Z1134⟩,⟨Z2140,(R Z7162 u64 64),Z2140,Z2140⟩,(R u121 Z2977 121)⟩,⟨⟨Z328,(R Z4698 u124 124),Z328,Z328⟩,⟨Z1340,Z5658,Z1340,Z1340⟩,⟨Z2406,(R Z7666 u64 64),Z2406,Z2406⟩,Z3341⟩,⟨⟨(R u68 Z587 68),(R (R Z4859 u78 78) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1734,Z6358,Z1734,Z1734⟩,⟨Z2678,(R Z7845 u64 64),Z2678,Z2678⟩,Z3633⟩,⟨⟨(R Z941 u27 27),(R Z5040 u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1954,(R Z6763 u64 64),Z1954,Z1954⟩,(R u117 Z2833 117),Z3854⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4332 u27 27) u91 91) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1177,(R (R Z5452 u27 27) u91 91),Z1177,Z1177⟩,⟨Z2207,(R Z7284 u111 111),Z2207,Z2207⟩,(R Z3073 u64 64)⟩,⟨⟨(R u68 Z372 68),(R Z4759 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1495 u125 125),(R (R Z5735 u112 112) u124 124),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u16 Z2472 16),(R Z7704 u64 64),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3388⟩,⟨⟨(R u16 Z707 16),(R Z4889 u78 78),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1797,(R Z6493 u30 30),Z1797,Z1797⟩,(R u53 Z2725 53),Z3696⟩,⟨⟨(R u68 Z999 68),(R Z5155 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1982,(R Z6873 u64 64),Z1982,Z1982⟩,(R Z2885 u64 64),Z3881⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4406,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1230 u96 96),(R (R (R Z5474 u27 27) u91 91) u112 112),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2241 u111 111),(R (R Z7397 u64 64) u77 77),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3199⟩,⟨⟨Z461,(R (R (R Z4801 u27 27) u78 78) u91 91),Z461,Z461⟩,⟨(R u32 Z1557 32),(R Z5838 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2599,(R (R Z7756 u30 30) u111 111),Z2599,Z2599⟩,Z3469⟩,⟨⟨(R u16 Z762 16),(R Z4945 u112 112),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R u4 Z1833 4),(R Z6553 u30 30),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R (R u117 Z2752 117) u125 125),Z3762⟩,⟨⟨(R u117 Z1058 117),(R (R Z5221 u27 27) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2028 u111 111),(R Z6989 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u57 Z2914 57),(R (R Z4023 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4034 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1067 117),(R Z5261 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2034,(R Z7008 u64 64),Z2034,Z2034⟩,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z208 65),(R Z4502 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),(R (R Z5479 u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,(R Z7512 u30 30),Z2254,Z2254⟩,(R Z3206 u125 125)⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4807 u27 27) u78 78) u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1568,(R Z5966 u77 77),Z1568,Z1568⟩,⟨Z2607,(R (R Z7762 u30 30) u64 64),Z2607,Z2607⟩,Z3489⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R (R Z4957 u27 27) u91 91),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R u68 Z1851 68),Z6606,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2758 53),Z3780⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4164 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,(R (R Z5325 u27 27) u91 91),Z1118,Z1118⟩,⟨(R Z2081 u112 112),Z7114,(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z2946⟩,⟨⟨(R Z280 u78 78),(R Z4649 u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1328,(R (R (R Z5506 u27 27) u91 91) u124 124),Z1328,Z1328⟩,⟨Z2360,Z7641,Z2360,Z2360⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u4 Z555 4),(R Z4845 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1659,Z6146,Z1659,Z1659⟩,⟨Z2663,(R (R Z7831 u64 64) u111 111),Z2663,Z2663⟩,Z3589⟩,⟨⟨Z887,Z5007,Z887,Z887⟩,⟨(R u117 Z1913 117),(R Z6686 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2806,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4275 u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1156,(R (R Z5426 u27 27) u91 91),Z1156,Z1156⟩,⟨Z2157,(R Z7177 u77 77),Z2157,Z2157⟩,(R u57 Z3000 57)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4735 u78 78),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u32 Z1413 32),(R Z5670 u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2411,(R Z7679 u111 111),Z2411,Z2411⟩,Z3357⟩,⟨⟨(R u16 Z653 16),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1761,Z6406,Z1761,Z1761⟩,Z2693,Z3644⟩,⟨⟨Z970,(R (R Z5090 u27 27) u91 91),Z970,Z970⟩,⟨Z1964,Z6818,Z1964,Z1964⟩,(R u117 Z2844 117),Z3862⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4346 u27 27) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,(R (R Z5458 u27 27) u91 91),Z1182,Z1182⟩,⟨Z2219,(R (R Z7343 u30 30) u77 77),Z2219,Z2219⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u1 Z392 1),(R Z4767 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1533,(R Z5755 u106 106),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7723,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3418⟩,⟨⟨(R u16 Z712 16),(R (R Z4895 u78 78) u124 124),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1813,Z6518,Z1813,Z1813⟩,(R u53 Z2735 53),Z3716⟩,⟨⟨(R u68 Z1010 68),(R (R Z5193 u27 27) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1998,(R Z6883 u64 64),Z1998,Z1998⟩,Z2901,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4045 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1079,(R Z5275 u106 106),Z1079,Z1079⟩,⟨Z2044,(R Z7028 u111 111),Z2044,Z2044⟩,(R u57 Z2929 57)⟩,⟨⟨Z228,(R (R Z4563 u106 106) u112 112),Z228,Z228⟩,⟨(R u121 Z1271 121),(R (R (R (R Z5491 u27 27) u91 91) u112 112) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2290 u106 106) u112 112),Z7552,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,(R Z3232 u64 64)⟩,⟨⟨Z515,(R (R (R Z4811 u27 27) u78 78) u91 91),Z515,Z515⟩,⟨Z1595,Z6006,Z1595,Z1595⟩,⟨Z2611,Z7787,Z2611,Z2611⟩,Z3501⟩,⟨⟨(R u1 Z814 1),(R (R Z4962 u27 27) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1859 68),Z6634,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2762 53),Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4182,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1124,(R Z5376 u106 106),Z1124,Z1124⟩,⟨(R u57 Z2093 57),Z7123,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z2950 57)⟩,⟨⟨Z303,(R Z4670 u112 112),Z303,Z303⟩,⟨Z1333,(R Z5532 u106 106),Z1333,Z1333⟩,⟨Z2364,(R Z7646 u30 30),Z2364,Z2364⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4849 u78 78) u106 106),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u65 Z1694 65),(R Z6193 u30 30),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,(R Z7836 u64 64),Z2668,Z2668⟩,Z3596⟩,⟨⟨Z911,(R (R Z5014 u106 106) u112 112),Z911,Z911⟩,⟨Z1931,(R Z6721 u30 30),Z1931,Z1931⟩,(R u53 Z2810 53),Z3831⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4302 u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1163,(R (R Z5443 u27 27) u91 91),Z1163,Z1163⟩,⟨Z2162,(R Z7237 u64 64),Z2162,Z2162⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z346 4),(R (R Z4744 u78 78) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5691 u112 112),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2455,(R Z7684 u64 64),Z2455,Z2455⟩,Z3375⟩,⟨⟨Z659,(R (R Z4873 u78 78) u124 124),Z659,Z659⟩,⟨Z1765,(R Z6453 u30 30),Z1765,Z1765⟩,(R Z2713 u124 124),Z3651⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5095 u27 27) u91 91) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1970,Z6833,Z1970,Z1970⟩,(R u117 Z2848 117),Z3874⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4354 u27 27) u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1191 32),(R (R (R Z5464 u27 27) u91 91) u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2230,(R (R (R Z7361 u30 30) u64 64) u77 77),Z2230,Z2230⟩,(R Z3179 u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z4779 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1548 u96 96),(R Z5774 u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7732 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3425⟩,⟨⟨Z718,(R (R Z4902 u78 78) u124 124),Z718,Z718⟩,⟨Z1817,(R Z6534 u30 30),Z1817,Z1817⟩,(R u117 Z2741 117),Z3727⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z5212 u27 27) u91 91) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2009,(R Z6916 u64 64),Z2009,Z2009⟩,Z2905,(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4064 u27 27) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1104,(R (R Z5295 u112 112) u124 124),Z1104,Z1104⟩,⟨Z2057,(R Z7036 u64 64),Z2057,Z2057⟩,(R u121 Z2934 121)⟩,⟨⟨Z250,(R (R Z4578 u106 106) u124 124),Z250,Z250⟩,⟨Z1302,(R (R Z5495 u27 27) u91 91),Z1302,Z1302⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R Z7565 u64 64) u111 111),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,Z3237⟩,⟨⟨(R Z540 u91 91),(R (R Z4816 u78 78) u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6026 u64 64),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2635,Z7803,Z2635,Z2635⟩,Z3527⟩,⟨⟨(R u65 Z845 65),Z4991,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1864 68),Z6666,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2782 117),Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4230,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1128,(R Z5399 u112 112),Z1128,Z1128⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7128 u30 30),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u57 Z2954 57)⟩,⟨⟨Z322,(R Z4683 u124 124),Z322,Z322⟩,⟨Z1337,(R Z5552 u112 112),Z1337,Z1337⟩,⟨Z2368,(R (R Z7651 u30 30) u64 64),Z2368,Z2368⟩,Z3331⟩,⟨⟨(R u68 Z580 68),(R (R Z4856 u78 78) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1723,(R (R Z6254 u30 30) u77 77),Z1723,Z1723⟩,⟨Z2674,(R Z7842 u64 64),Z2674,Z2674⟩,Z3619⟩,⟨⟨Z930,Z5024,Z930,Z930⟩,⟨Z1948,Z6740,Z1948,Z1948⟩,(R u53 Z2820 53),Z3837⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4322 u27 27) u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1172,(R (R Z5448 u27 27) u91 91),Z1172,Z1172⟩,⟨Z2195,(R Z7262 u111 111),Z2195,Z2195⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z361 68),(R Z4756 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1470 u30 30),(R Z5715 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u16 Z2463 16),(R Z7692 u30 30),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3384⟩,⟨⟨Z670,(R (R (R Z4886 u78 78) u112 112) u124 124),Z670,Z670⟩,⟨Z1789,Z6478,Z1789,Z1789⟩,(R Z2718 u124 124),Z3684⟩,⟨⟨(R u4 Z987 4),(R (R Z5100 u27 27) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1975,(R Z6843 u30 30),Z1975,Z1975⟩,(R Z2881 u64 64),Z3878⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4366 u27 27) u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1212,(R (R (R (R Z5470 u27 27) u91 91) u106 106) u124 124),Z1212,Z1212⟩,⟨(R Z2238 u111 111),(R (R Z7389 u77 77) u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3183 u30 30)⟩,⟨⟨Z440,(R Z4793 u78 78),Z440,Z440⟩,⟨Z1553,(R (R Z5799 u112 112) u124 124),Z1553,Z1553⟩,⟨Z2582,(R (R Z7740 u30 30) u64 64),Z2582,Z2582⟩,Z3441⟩,⟨⟨(R (R (R Z754 u77 77) u80 80) u111 111),Z4928,(R (R (R Z754 u77 77) u80 80) u111 111),(R (R (R Z754 u77 77) u80 80) u111 111)⟩,⟨(R u4 Z1827 4),(R Z6545 u30 30),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2747 117),Z3756⟩,⟨⟨(R u53 Z1038 53),(R (R Z5217 u27 27) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2025 u111 111),(R Z6958 u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z2909,(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4134,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,(R (R (R Z5320 u27 27) u91 91) u112 112),Z1113,Z1113⟩,⟨Z2066,Z7084,Z2066,Z2066⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z275 u78 78),Z4599,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1317,(R (R (R Z5500 u27 27) u91 91) u124 124),Z1317,Z1317⟩,⟨(R (R u109 (R Z2346 u77 77) 109) u125 125),(R Z7626 u64 64),(R (R u109 (R Z2346 u77 77) 109) u125 125),(R (R u109 (R Z2346 u77 77) 109) u125 125)⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨Z546,(R Z4822 u78 78),Z546,Z546⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6126,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2659,Z7810,Z2659,Z2659⟩,Z3539⟩,⟨⟨Z864,Z5000,Z864,Z864⟩,⟨(R u117 Z1900 117),Z6673,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2786 117),Z3805⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4254 u27 27) u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1135,(R (R (R Z5421 u27 27) u91 91) u106 106),Z1135,Z1135⟩,⟨Z2147,Z7165,Z2147,Z2147⟩,(R u121 Z2979 121)⟩,⟨⟨Z329,(R Z4709 u124 124),Z329,Z329⟩,⟨Z1394,(R Z5660 u124 124),Z1394,Z1394⟩,⟨Z2407,(R Z7672 u64 64),Z2407,Z2407⟩,Z3351⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1735,(R Z6361 u30 30),Z1735,Z1735⟩,⟨Z2680,(R (R Z7847 u64 64) u111 111),Z2680,Z2680⟩,Z3637⟩,⟨⟨(R Z964 u91 91),Z5047,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1959,(R (R Z6769 u30 30) u77 77),Z1959,Z1959⟩,(R u117 Z2834 117),Z3858⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4334 u27 27) u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1178,(R (R Z5453 u27 27) u91 91),Z1178,Z1178⟩,⟨Z2210,(R Z7286 u64 64),Z2210,Z2210⟩,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z373 68),(R (R Z4761 u78 78) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1496 u77 77) u125 125),(R Z5737 u112 112),(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨(R Z2475 u64 64),Z7707,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3390⟩,⟨⟨(R u16 Z708 16),(R Z4890 u78 78),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1799,(R Z6494 u30 30),Z1799,Z1799⟩,(R u53 Z2726 53),Z3707⟩,⟨⟨(R u68 Z1002 68),(R Z5158 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1984,Z6874,Z1984,Z1984⟩,Z2890,Z3882⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4410 u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1232 u96 96),(R (R Z5475 u27 27) u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2242,Z7501,Z2242,Z2242⟩,Z3200⟩,⟨⟨Z462,(R (R (R Z4802 u27 27) u78 78) u91 91),Z462,Z462⟩,⟨(R u32 Z1561 32),(R Z5839 u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2600,(R (R Z7758 u30 30) u64 64),Z2600,Z2600⟩,Z3470⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R (R Z4952 u27 27) u91 91),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R u4 Z1834 4),(R (R Z6557 u30 30) u111 111),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2754 53),Z3763⟩,⟨⟨(R u117 Z1059 117),Z5234,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2029 u111 111),(R Z6991 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z2916 57),(R Z4026 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21389 ok21389)
