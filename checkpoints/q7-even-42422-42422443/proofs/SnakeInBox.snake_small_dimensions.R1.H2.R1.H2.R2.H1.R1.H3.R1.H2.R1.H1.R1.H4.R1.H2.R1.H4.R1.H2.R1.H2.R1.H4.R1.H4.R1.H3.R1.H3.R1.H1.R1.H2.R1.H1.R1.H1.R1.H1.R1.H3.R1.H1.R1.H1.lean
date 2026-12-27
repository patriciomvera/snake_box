import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s31707 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440993) (lf 6051198666989325418510) (lf 90117)) (node (lf 3288670247) (lf 15436128358) (lf 122059750867024) (lf 3288670247)) (node (lf 12322920480632667160590) (lf 139646433132588) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523735143) (lf 1144039658134208596) (lf 8523735143) (lf 8523735143))) (node (node (lf 1138699) (lf 8925839388) (lf 7969714097152671875092) (lf 1138699)) (node (lf 3959857203) (lf 442396) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623812) (lf 131953073193006) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852564565) (lf 1022425976460066828) (lf 7852564565) (lf 7852564565))) (node (node (lf 10403094675) (lf 918829990421299246) (lf 122058408378390) (lf 10403094675)) (node (lf 12685107355) (lf 138546786959390) (lf 12685107355) (lf 12685107355)) (node (lf 138553499295948) (lf 1026932871938015286) (lf 138553499295948) (lf 138553499295948)) (node (lf 1720444884832141422) (lf 124807187529760) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 102264984453258) (lf 963872583764852794) (lf 7969930276531855818784) (lf 102264984453258)) (node (lf 5436416071) (lf 1026938369496236062) (lf 5436416071) (lf 5436416071)) (node (lf 1108012517094375590) (lf 136351925076026) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3440943) (lf 124809469624400) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597575) (lf 3228009) (lf 6789095451536813932558) (lf 1597575)) (node (lf 3959791659) (lf 1080989262411497479) (lf 936857581124190278) (lf 3959791659)) (node (lf 8781650092566125265038) (lf 1144040757645852716) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 9150666042126304673878) (lf 1974385) (lf 1974385))) (node (node (lf 42334217805837) (lf 125353251864604) (lf 882808890990297108) (lf 42334217805837)) (node (lf 11363716797751741530132) (lf 1080976068271767580) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 122610110881991) (lf 7896044232040197341236) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800631) (lf 124809334865934) (lf 8523800631) (lf 8523800631))) (node (node (lf 83572884127876) (lf 98964972421172) (lf 990879889286758426) (lf 83572884127876)) (node (lf 1548465) (lf 12080021534) (lf 1548465) (lf 1548465)) (node (lf 193520556769312) (lf 1144031961552699446) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178761) (lf 1022435873675477028) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 963882479369502796) (lf 122058408493092) (lf 1318945)) (node (lf 5302231115) (lf 1080989262411497502) (lf 5302231115) (lf 5302231115)) (node (lf 108807751456828358694338600) (lf 13690896460) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178809) (lf 5903597691702104670220) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1613957) (lf 3424627) (lf 7305649321597894688782) (lf 1613957)) (node (lf 26941189349391) (lf 95660598870044) (lf 1818728) (lf 26941189349391)) (node (lf 101553901350691461164236816) (lf 1026916379263418414) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958547) (lf 139653412798566) (lf 958547) (lf 958547))) (node (node (lf 783705509597364358) (lf 117653515780103) (lf 14765162516) (lf 783705509597364358)) (node (lf 9002839869819446395028) (lf 1117010363385823260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 1144013269855010868) (lf 1777753) (lf 1777753)) (node (lf 13872496542763149099064) (lf 15234924564) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3825410071) (lf 1035926879268028468) (lf 12617728026) (lf 3825410071)) (node (lf 14161633475) (lf 927843783054671902) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714698912) (lf 1144046255204073526) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326229) (lf 1022435874480783408) (lf 3326229) (lf 3326229))) (node (node (lf 11208532131) (lf 1144027563506122757) (lf 14899527718) (lf 11208532131)) (node (lf 12249124497688531386436) (lf 1080959575597105196) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941675) (lf 9371972922318135263308) (lf 1941675) (lf 1941675)) (node (lf 3342661) (lf 84671790792716) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1106053) (lf 3441021) (lf 118756785979406) (lf 1106053)) (node (lf 11745419407) (lf 113254932512796) (lf 11745419407) (lf 11745419407)) (node (lf 8855378520966094717072) (lf 8412634127599762243630) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023635) (lf 9372063007504822370404) (lf 2023635) (lf 2023635))) (node (node (lf 9731956877) (lf 360453) (lf 6125057705276382412822) (lf 9731956877)) (node (lf 11511025036863824265240) (lf 1117019159478976540) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136904298930391) (lf 8486529193584326639668) (lf 136904298930391) (lf 136904298930391)) (node (lf 1711436586065756268) (lf 1022418280818081818) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563942553) (lf 8926167094) (lf 91270202834976) (lf 14563942553)) (node (lf 1630279) (lf 113255335444510) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 9371873833230728282170) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277089) (lf 15235252328) (lf 3277089) (lf 3277089))) (node (node (lf 1026919682161262724) (lf 138546787287047) (lf 11812012080) (lf 1026919682161262724)) (node (lf 121509793800333) (lf 1080966172666970156) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 139651802185806) (lf 7315693645) (lf 7315693645)) (node (lf 3375445) (lf 101164465455116) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155659) (lf 3391845) (lf 81373390077966) (lf 155659)) (node (lf 3825541157) (lf 16643981317) (lf 14765490280) (lf 3825541157)) (node (lf 114912858267791) (lf 15033172012) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735087) (lf 1144046255204073556) (lf 8523735087) (lf 8523735087))) (node (node (lf 9597722763) (lf 98964972404764) (lf 846766899831537684) (lf 9597722763)) (node (lf 12550840499) (lf 138546787041308) (lf 12550840499) (lf 12550840499)) (node (lf 12544308434414017740820) (lf 9371972905825460846638) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712114405) (lf 124809469067276) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013723795) (lf 11677319173) (lf 999913476552523798) (lf 12013723795)) (node (lf 9224218816401005428890) (lf 837765192095219742) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202833862871) (lf 1144026463994478646) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114783967) (lf 1022435873407041568) (lf 17114783967) (lf 17114783967))) (node (node (lf 18143888187405) (lf 1008908580038639674) (lf 14765260832) (lf 18143888187405)) (node (lf 5973286981) (lf 1144031961552699422) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498697) (lf 9371954898024021098554) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178801) (lf 124809335472216) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3391851) (lf 6051252710184853962766) (lf 1335443)) (node (lf 12550791339) (lf 1144039658134208517) (lf 14899789894) (lf 12550791339)) (node (lf 62127843434573) (lf 7527082325669036064814) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 131956428636256) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81000834017453136398098436) (lf 136347495137287) (lf 103364025974804) (lf 81000834017453136398098436)) (node (lf 101716973740181) (lf 1008919572671741980) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 9150422829054728552500) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114800375) (lf 675621314609987604) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 927840488210939956) (lf 90170288537626) (lf 1237015)) (node (lf 1450145) (lf 1144013269854748702) (lf 1450145) (lf 1450145)) (node (lf 123710025212113) (lf 16107044918) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293449) (lf 1022418281623388198) (lf 3293449) (lf 3293449))) (node (node (lf 53328528793617) (lf 1117004866700378188) (lf 14765293604) (lf 53328528793617)) (node (lf 5302214667) (lf 1117019159478976542) (lf 5302214667) (lf 5302214667)) (node (lf 893003) (lf 8486466156383682871372) (lf 893003) (lf 893003)) (node (lf 3359035) (lf 78074720927756) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3252619) (lf 7674638246268285353998) (lf 581639)) (node (lf 11142328842871013457934) (lf 112155286552604) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 132506252353743) (lf 837765193840148526) (lf 132506252353743) (lf 132506252353743)) (node (lf 974899) (lf 138555109113976) (lf 974899) (lf 974899))) (node (node (lf 927837190347636870) (lf 126452897726494) (lf 6789095455934860443670) (lf 927837190347636870)) (node (lf 31339772796951) (lf 15435874332) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526963769431) (lf 8855401024664405458996) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905708437688) (lf 1022413882503069718) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5972893717) (lf 1135006071070359604) (lf 114359544709146) (lf 5972893717)) (node (lf 46734412161093) (lf 1026922976333217822) (lf 46734412161093) (lf 46734412161093)) (node (lf 827491) (lf 8265060181606887161914) (lf 827491) (lf 827491)) (node (lf 3277079) (lf 15235153968) (lf 3277079) (lf 3277079))) (node (node (lf 12013887651) (lf 1089620) (lf 120958896963632) (lf 12013887651)) (node (lf 12249124496039062568972) (lf 98961684070444) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958059) (lf 9372026965513663807564) (lf 1958059) (lf 1958059)) (node (lf 3260743) (lf 7674566187574735667212) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646727) (lf 3359103) (lf 9530310670) (lf 1646727)) (node (lf 26941189365801) (lf 123151745122332) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728595) (lf 113261375242286) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 9298276032309361573990) (lf 2056371) (lf 2056371))) (node (node (lf 10805715085) (lf 131950321729580) (lf 747680008495218710) (lf 10805715085)) (node (lf 12416622761) (lf 1135039055815114780) (lf 12416622761) (lf 12416622761)) (node (lf 136904298930377) (lf 8855473082258443518004) (lf 136904298930377) (lf 136904298930377)) (node (lf 1711436586065756268) (lf 1022431474957811738) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 32437673631771) (lf 125351036895237) (lf 999895885037305888) (lf 32437673631771)) (node (lf 98531217785703672605851654) (lf 1117005965339246622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062975421309026468) (lf 1080966172667183162) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3309861) (lf 1022425980218163268) (lf 3309861) (lf 3309861))) (node (node (lf 56628003282983) (lf 1026938369496236037) (lf 12617973816) (lf 56628003282983)) (node (lf 8117504253868195217548) (lf 1008918473160097836) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 1135024762163740756) (lf 7315497005) (lf 7315497005)) (node (lf 3408215) (lf 103363489103884) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 846759202847375374) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 16912449543) (lf 7674737355146901635140) (lf 7046897705)) (node (lf 122609439695047) (lf 16643981356) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175194319) (lf 131955757547606) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403045515) (lf 112159112134684) (lf 90169885884436) (lf 10403045515)) (node (lf 12550824083) (lf 1116994970222805020) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 9372062977818008420398) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547829) (lf 1022399588314824718) (lf 16443547829) (lf 16443547829))) (node (node (lf 1220629) (lf 1026916381478387758) (lf 122055857864726) (lf 1220629)) (node (lf 16980091061) (lf 11677319198) (lf 16980091061) (lf 16980091061)) (node (lf 139653010940118) (lf 1144027563506122806) (lf 139653010940118) (lf 139653010940118)) (node (lf 3260675) (lf 15235022880) (lf 3260675) (lf 3260675))) (node (node (lf 1279039888305586188) (lf 1080966174076698682) (lf 846768000416923684) (lf 1279039888305586188)) (node (lf 7047159881) (lf 16107044894) (lf 7047159881) (lf 7047159881)) (node (lf 66527500754985) (lf 9298239979323086733370) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391797) (lf 15235481688) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3285391) (lf 7969714093854136991758) (lf 1089541)) (node (lf 26941055131685) (lf 1080990363332509798) (lf 14899871824) (lf 26941055131685)) (node (lf 62128917192781) (lf 98967723868206) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124990160) (lf 126459138850916) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 112159649513604) (lf 98959536406533) (lf 882786897804951572) (lf 112159649513604)) (node (lf 103916265447589) (lf 123151745450012) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 8265060178308352278580) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783959) (lf 1022418280415428628) (lf 17114783959) (lf 17114783959))) (node (node (lf 84023517546404981246148614) (lf 963869285229969460) (lf 96767358402586) (lf 84023517546404981246148614)) (node (lf 12416589985) (lf 117653515976734) (lf 12416589985) (lf 12416589985)) (node (lf 123710025113761) (lf 1026943867054456886) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260685) (lf 1022431475763118118) (lf 3260685) (lf 3260685))) (node (node (lf 10625756950164884619280) (lf 113255335444485) (lf 101166210285606) (lf 10625756950164884619280)) (node (lf 13893198019) (lf 1135043453861691422) (lf 13893198019) (lf 13893198019)) (node (lf 909355) (lf 126457528238156) (lf 909355) (lf 909355)) (node (lf 3506491) (lf 990873291277369356) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 3449251) (lf 101164599672846) (lf 1630343)) (node (lf 11879702699) (lf 245788) (lf 11879702699) (lf 11879702699)) (node (lf 132505178579145) (lf 8412553062806469427246) (lf 132505178579145) (lf 132505178579145)) (node (lf 111830139851395718072385586) (lf 8855464099248444571744) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473615) (lf 98959536521221) (lf 84672461881366) (lf 3288473615)) (node (lf 11437512781245968695318) (lf 17046683676) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 66526426865689) (lf 125356405981236) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905573990584) (lf 1022435872735952918) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10268893333) (lf 102263507337270) (lf 122056126300186) (lf 10268893333)) (node (lf 97926681079912863791333380) (lf 1144016568389681182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876195) (lf 9298077849736501100602) (lf 1876195) (lf 1876195)) (node (lf 3244315) (lf 1022425979412856888) (lf 3244315) (lf 3244315))) (node (node (lf 29140078370853) (lf 125353251864660) (lf 882802290967740464) (lf 29140078370853)) (node (lf 112713566560397) (lf 1144013269854748716) (lf 112713566560397) (lf 112713566560397)) (node (lf 1663147) (lf 1080977167783460942) (lf 1663147) (lf 1663147)) (node (lf 3457357) (lf 846766899294666764) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646725) (lf 3473791) (lf 7969669061156398088212) (lf 1646725)) (node (lf 11879702697) (lf 11677319196) (lf 11879702697) (lf 11879702697)) (node (lf 5839151171) (lf 1026916379263664174) (lf 5839151171) (lf 5839151171)) (node (lf 2007157) (lf 1022395190134030348) (lf 2007157) (lf 2007157))) (node (node (lf 14027071633) (lf 139646903238700) (lf 96767089967126) (lf 14027071633)) (node (lf 16711622809) (lf 95660598984734) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867454570648) (lf 9150666023434607001652) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 139104127525053) (lf 124804905369626) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85231410240267290920763402) (lf 131950455947318) (lf 101165807632416) (lf 85231410240267290920763402)) (node (lf 127008023109831) (lf 123151745450014) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273252903) (lf 8412679170193105797178) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309863) (lf 13154148420) (lf 3309863) (lf 3309863))) (node (node (lf 127005338443943) (lf 1117010363385823237) (lf 118759604551736) (lf 127005338443943)) (node (lf 8707854109071898083468) (lf 1144026463994478636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484325) (lf 15435874388) (lf 16980484325) (lf 16980484325)) (node (lf 3178841) (lf 882782499758440460) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 990874390923231246) (lf 1597573)) (node (lf 11879653541) (lf 1080987063388209157) (lf 972885278631592004) (lf 11879653541)) (node (lf 8781650092566125297862) (lf 1080987063388209196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911023) (lf 8486529212276024311894) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 229381) (lf 96766955749396) (lf 13624369291)) (node (lf 31339638579221) (lf 112155823800348) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104419557713690646) (lf 1008905279020384308) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8121147479) (lf 1022413881966198798) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980732527781374738436) (lf 1116988374025961518) (lf 6789122479731647971354) (lf 83418980732527781374738436)) (node (lf 2089135) (lf 1135002771930857502) (lf 2089135) (lf 2089135)) (node (lf 1843297) (lf 14362001462) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 1022418281489170468) (lf 3482023) (lf 3482023))) (node (node (lf 17044242358287) (lf 1144016568860000314) (lf 96768029491236) (lf 17044242358287)) (node (lf 14027399365) (lf 1080987063388209182) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738633) (lf 113263388508236) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522869) (lf 2056412) (lf 3522869) (lf 3522869)))) (node (node (node (lf 565253) (lf 3457393) (lf 6125057700878335901710) (lf 565253)) (node (lf 90673421184014633310388236) (lf 1135039056419192944) (lf 14899937368) (lf 90673421184014633310388236)) (node (lf 62128917192721) (lf 9371756733043346669614) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507124760752) (lf 139653278580836) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 81604190059559036492267526) (lf 102263641554974) (lf 972858890352525332) (lf 81604190059559036492267526)) (node (lf 134702591025301) (lf 139646433132572) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 8855364995867386429492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466164312) (lf 1022435872601735188) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117657878806662) (lf 1008905279020367877) (lf 972880883940524058) (lf 117657878806662)) (node (lf 13356277955) (lf 136347495350302) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 1144039658134208566) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260687) (lf 124807187660848) (lf 3260687) (lf 3260687))) (node (node (lf 123156108083344) (lf 1026933971449659397) (lf 882796793409601574) (lf 123156108083344)) (node (lf 44535388921869) (lf 837765192095219756) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958125) (lf 139651667968076) (lf 1958125) (lf 1958125)) (node (lf 3178821) (lf 82472767504396) (lf 3178821) (lf 3178821)))) (node (node (node (lf 598021) (lf 3219847) (lf 882783599270068238) (lf 598021)) (node (lf 11879702671) (lf 136347495153692) (lf 11879702671) (lf 11879702671)) (node (lf 132506252353737) (lf 9371783754641110941742) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007251) (lf 9371981942711529554020) (lf 2007251) (lf 2007251))) (node (node (lf 5435957261) (lf 102263507337260) (lf 7969714098252183502870) (lf 5435957261)) (node (lf 66524279136309) (lf 1080989262411497500) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048106303450790821912) (lf 138550545711156) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2072827) (lf 15234940950) (lf 2072827) (lf 2072827))) (node (node (lf 10805780629) (lf 113254932594693) (lf 846766900636844064) (lf 10805780629)) (node (lf 8412634141899923931268) (lf 1080976068271767582) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 8265069188806141919290) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 12348842040) (lf 3490079) (lf 3490079))) (node (node (lf 125906229436579) (lf 136348368306260) (lf 114361021104176) (lf 125906229436579)) (node (lf 130306960662733) (lf 138546787041324) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389533805) (lf 126457662455886) (lf 8389533805) (lf 8389533805)) (node (lf 3178833) (lf 7231916387398939181068) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1384601) (lf 8925921287) (lf 999883789603913748) (lf 1384601)) (node (lf 16174686353) (lf 1008905279020367900) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369477) (lf 9371909855430677545006) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121131061) (lf 1022405085738827788) (lf 8121131061) (lf 8121131061))) (node (node (lf 1543675923) (lf 95666437537838) (lf 999900282412793878) (lf 1543675923)) (node (lf 1414197357163462682) (lf 117653515894814) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 139103322218701) (lf 12482723894) (lf 139103322218701) (lf 139103322218701)) (node (lf 1139548160517701820) (lf 1022407286104293408) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10403070090) (lf 139646903238710) (lf 12617777184) (lf 10403070090)) (node (lf 8486466157489772093574) (lf 136347495596062) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143297191) (lf 123157785346106) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506477) (lf 124807858159686) (lf 3506477) (lf 3506477))) (node (node (lf 1035923583082487942) (lf 15033171973) (lf 107764756840516) (lf 1035923583082487942)) (node (lf 43435743043599) (lf 688172) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211047) (lf 17046683732) (lf 7584211047) (lf 7584211047)) (node (lf 3342681) (lf 14765096972) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 7969660050658608447502) (lf 155653)) (node (lf 3825541159) (lf 16107044869) (lf 13960183888) (lf 3825541159)) (node (lf 114912858300559) (lf 14362001452) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927759) (lf 1080990361923141716) (lf 7449927759) (lf 7449927759))) (node (node (lf 1006739467) (lf 95666437472284) (lf 990879888884105236) (lf 1006739467)) (node (lf 3959873587) (lf 123151745204252) (lf 3959873587) (lf 3959873587)) (node (lf 12544182333624451366932) (lf 136351119769646) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7852564533) (lf 1022431474018287628) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013707411) (lf 95663149137925) (lf 12617695254) (lf 12013707411)) (node (lf 103916399648923) (lf 139646432804894) (lf 103916399648923) (lf 103916399648923)) (node (lf 16913244364) (lf 1035940071326974006) (lf 16913244364) (lf 16913244364)) (node (lf 210015244730486) (lf 1022424878290599968) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 18143888236565) (lf 12482723845) (lf 990906277968871456) (lf 18143888236565)) (node (lf 5973286983) (lf 1035945568885194782) (lf 5973286983) (lf 5973286983)) (node (lf 9076870067985174806694) (lf 138550948364346) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457327) (lf 124808529248336) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3260777) (lf 7674539167076483022862) (lf 1204363)) (node (lf 3959808043) (lf 1117018060839911524) (lf 114362497499206) (lf 3959808043)) (node (lf 8781650092016033906830) (lf 1144050653250650156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129454063665) (lf 9372026971011221946454) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 80999653353768227677749252) (lf 126452763508764) (lf 972880883537870868) (lf 80999653353768227677749252)) (node (lf 11363716796102272647188) (lf 1117004865827602460) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135804653084887) (lf 102266661453876) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798679) (lf 124804100063246) (lf 7986798679) (lf 7986798679))) (node (node (lf 810731505810817156) (lf 837768495663366196) (lf 999887088541499418) (lf 810731505810817156)) (node (lf 1548449) (lf 1026919677798285342) (lf 1548449) (lf 1548449)) (node (lf 193520556703776) (lf 15033172022) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211529) (lf 124805576458276) (lf 3211529) (lf 3211529))) (node (node (lf 18144022470681) (lf 13690830853) (lf 12617809956) (lf 18144022470681)) (node (lf 5167996995) (lf 1117018059967332382) (lf 5167996995) (lf 5167996995)) (node (lf 108807751488355205353373736) (lf 1144026463994544204) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227961) (lf 6051171644292049518604) (lf 3227961) (lf 3227961)))) (node (node (node (lf 122887) (lf 3473779) (lf 90169483231246) (lf 122887)) (node (lf 26941189316623) (lf 98959536406556) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573325) (lf 1135002771930923054) (lf 123709085573325) (lf 123709085573325)) (node (lf 958515) (lf 136355548954736) (lf 958515) (lf 958515))) (node (node (lf 927820697673220230) (lf 245765) (lf 14899380244) (lf 927820697673220230)) (node (lf 9002857884217955877012) (lf 1144031961552699420) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 117659824472116) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775325369) (lf 16845537300) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5972893719) (lf 1080962875541815348) (lf 990899680496353306) (lf 5972893719)) (node (lf 1613893) (lf 102260219002910) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 1144050653250650166) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162391) (lf 124809335144496) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 1144027563506122759) (lf 846777896827027504) (lf 11476967587)) (node (lf 12248998395249496195084) (lf 1144009971319816236) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958115) (lf 8855473095452583051340) (lf 1958115) (lf 1958115)) (node (lf 3162439) (lf 6051252709085342334988) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1187975) (lf 3473789) (lf 14765113358) (lf 1187975)) (node (lf 16040452239) (lf 5637505052) (lf 16040452239) (lf 16040452239)) (node (lf 8855446076609906966672) (lf 8486421103894734667822) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023603) (lf 9372081021903331885156) (lf 2023603) (lf 2023603))) (node (node (lf 10805715087) (lf 1089580) (lf 846766899965755414) (lf 10805715087)) (node (lf 94300641405253634983526424) (lf 1135033558256893980) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123709622509721) (lf 8855464075059188760628) (lf 123709622509721) (lf 123709622509721)) (node (lf 1711436586065756268) (lf 124807187480602) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14564139161) (lf 117656670355510) (lf 7674638256163890004000) (lf 14564139161)) (node (lf 56630151028807) (lf 963883575726948382) (lf 56630151028807) (lf 56630151028807)) (node (lf 134705543946405) (lf 12482936890) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326241) (lf 1540195) (lf 3326241) (lf 3326241))) (node (node (lf 1026919682362613892) (lf 139646903238740) (lf 882808893406216248) (lf 1026919682362613892)) (node (lf 130305886822541) (lf 1116994970222805036) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693613) (lf 8855464089352839921742) (lf 7315693613) (lf 7315693613)) (node (lf 3391829) (lf 882808890453426188) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286731) (lf 3424613) (lf 6051207674188580175886) (lf 286731)) (node (lf 7046766629) (lf 16644087928) (lf 1802428) (lf 7046766629)) (node (lf 131406606508239) (lf 15301640236) (lf 131406606508239) (lf 131406606508239)) (node (lf 7449731119) (lf 1144050653250650196) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 98965106622492) (lf 7231862348601457147924) (lf 10403029131)) (node (lf 12148170915) (lf 139646432886812) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486509076) (lf 9298194936729743179822) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712114357) (lf 124803965845516) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161207443) (lf 11678031918) (lf 114359276273686) (lf 14161207443)) (node (lf 12685107381) (lf 918829986595848222) (lf 12685107381) (lf 12685107381)) (node (lf 140202833862863) (lf 13825065014) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114718431) (lf 124809335013408) (lf 17114718431) (lf 17114718431))) (node (node (lf 1279039888305635348) (lf 1026922976333217797) (lf 122056528953376) (lf 1279039888305635348)) (node (lf 7047028805) (lf 15033171998) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498665) (lf 8855464078357723643962) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260721) (lf 124809469689944) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597587) (lf 3457387) (lf 6493974567954688507918) (lf 1597587)) (node (lf 12550758563) (lf 1144039658604183652) (lf 13288407110) (lf 12550758563)) (node (lf 62128917192783) (lf 7600869301964008489006) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488242360368) (lf 136354475212896) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 112709673787531) (lf 138547391594524) (lf 12617678868) (lf 112709673787531)) (node (lf 103915996995749) (lf 1080977167783411740) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609976631495) (lf 9297996781644673400884) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130791) (lf 1022401787740766228) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832447049751) (lf 98961684070405) (lf 91269800181786) (lf 47832447049751)) (node (lf 12685090993) (lf 102258474139678) (lf 12685090993) (lf 12685090993)) (node (lf 123710025212065) (lf 16643981366) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326217) (lf 124807187578918) (lf 3326217) (lf 3326217))) (node (node (lf 53328528777241) (lf 1135019265209892940) (lf 14899511332) (lf 53328528777241)) (node (lf 13893214411) (lf 1135033558256893982) (lf 13893214411) (lf 13893214411)) (node (lf 892971) (lf 8855401037858544992332) (lf 892971) (lf 892971)) (node (lf 3391803) (lf 6051198665889813790732) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1171591) (lf 3375481) (lf 7969786151448175050766) (lf 1171591)) (node (lf 11142328842871013425166) (lf 113254932398108) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 123709085573265) (lf 7896044228741662457902) (lf 123709085573265) (lf 123709085573265)) (node (lf 811091) (lf 139654620758136) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 131948911771653) (lf 7674539171474529533974) (lf 1187857)) (node (lf 31339772698647) (lf 16107044892) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332425) (lf 9298122882434240004148) (lf 53332287332425) (lf 53332287332425)) (node (lf 1121531563521802424) (lf 124807187447830) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3825475609) (lf 1144013269854748677) (lf 999917874867535898) (lf 3825475609)) (node (lf 55531042054213) (lf 1080966172666970142) (lf 55531042054213) (lf 55531042054213)) (node (lf 843875) (lf 8412634134196832010298) (lf 843875) (lf 843875)) (node (lf 3293463) (lf 11812167728) (lf 3293463) (lf 3293463))) (node (node (lf 1351717) (lf 123151745449989) (lf 122058408591408) (lf 1351717)) (node (lf 12249124497688531337228) (lf 12080021548) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1859787) (lf 9372062994310682837068) (lf 1859787) (lf 1859787)) (node (lf 3342663) (lf 7969714092754625363980) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1187973) (lf 3383707) (lf 5903633724897170210836) (lf 1187973)) (node (lf 62125695688749) (lf 131948911886364) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839167571) (lf 9298086850338686091310) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 9372063008604333998182) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 136348368306220) (lf 91269531746326) (lf 11879456909)) (node (lf 12416622745) (lf 1135043453861691420) (lf 12416622745) (lf 12416622745)) (node (lf 136904298930329) (lf 9150620987438333214772) (lf 136904298930329) (lf 136904298930329)) (node (lf 208915598835820) (lf 972862188551864346) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 32437539397643) (lf 125353251864630) (lf 96767761055776) (lf 32437539397643)) (node (lf 98531217821732469624815622) (lf 1135020364117164062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1099004218327990436) (lf 1135009369000935482) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3326245) (lf 1022431477776384068) (lf 3326245) (lf 3326245))) (node (node (lf 30239724199971) (lf 1026938369496236039) (lf 107764488110136) (lf 30239724199971)) (node (lf 8707800064226900869260) (lf 1026932871938015276) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177957) (lf 1144031961552699476) (lf 16175177957) (lf 16175177957)) (node (lf 3424599) (lf 12617613324) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3359079) (lf 7305586271203111387150) (lf 1138821)) (node (lf 11342766245) (lf 17046683653) (lf 891820485338775620) (lf 11342766245)) (node (lf 122609439694991) (lf 16912449580) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175194287) (lf 136353804124246) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 5637373957) (lf 7305658332095684329492) (lf 11476787339)) (node (lf 837768498751226002) (lf 1135009369000722460) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12618104419557713788998) (lf 9372080992216517935150) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023543) (lf 1022401787338113038) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509587) (lf 1035923580733145134) (lf 14899396630) (lf 46731190509587)) (node (lf 138551150198964) (lf 1008901980485435422) (lf 138551150198964) (lf 138551150198964)) (node (lf 139653010940110) (lf 688182) (lf 139653010940110) (lf 139653010940110)) (node (lf 3293443) (lf 16845635616) (lf 3293443) (lf 3293443))) (node (node (lf 18144022454295) (lf 1116994971095728186) (lf 7969741127546529169444) (lf 18144022454295)) (node (lf 13490512069) (lf 16643981342) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642341) (lf 9372026955618059157562) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 16846094424) (lf 3424565) (lf 3424565)))) (node (node (node (lf 106501) (lf 3375473) (lf 990879888481452046) (lf 106501)) (node (lf 24741897609229) (lf 1135033558861054054) (lf 13959495760) (lf 24741897609229)) (node (lf 53331750395921) (lf 8264952088618760306734) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507124990128) (lf 131956697071716) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 112159850864772) (lf 8925921310) (lf 108861583835156) (lf 112159850864772)) (node (lf 103916265447573) (lf 131948912214044) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068439) (lf 8486421107193269551156) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 124807187431444) (lf 16577781975) (lf 16577781975))) (node (node (lf 83573018345606) (lf 12080021509) (lf 999900282681229338) (lf 83573018345606)) (node (lf 103366442483872) (lf 442398) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709890961617) (lf 1035951066443415606) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162383) (lf 124805710676006) (lf 3162383) (lf 3162383))) (node (node (lf 10625756950164750401552) (lf 113258623828046) (lf 882808892198256678) (lf 10625756950164750401552)) (node (lf 13893197963) (lf 1144050653250650142) (lf 13893197963) (lf 13893197963)) (node (lf 811051) (lf 131955086458956) (lf 811051) (lf 811051)) (node (lf 3522875) (lf 999880490532110348) (lf 3522875) (lf 3522875)))) (node (node (node (lf 139269) (lf 3506553) (lf 120958896685070) (lf 139269)) (node (lf 97318524510351) (lf 123151745007644) (lf 97318524510351) (lf 97318524510351)) (node (lf 132506252353741) (lf 8855274920576303972398) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023669) (lf 9371972933313251541088) (lf 2023669) (lf 2023669))) (node (node (lf 5435957263) (lf 98964972404780) (lf 6493974572352735019030) (lf 5435957263)) (node (lf 11437512780695877238806) (lf 1026943867054456860) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769417) (lf 126455917625396) (lf 66526963769417) (lf 66526963769417)) (node (lf 1024123) (lf 124809334931478) (lf 1024123) (lf 1024123))) (node (node (lf 10805780631) (lf 102263641554998) (lf 14899429402) (lf 10805780631)) (node (lf 97926681115941660810297348) (lf 13690830878) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892579) (lf 9371864826031473524794) (lf 1892579) (lf 1892579)) (node (lf 3490077) (lf 1022431476971077688) (lf 3490077) (lf 3490077))) (node (node (lf 55528894341157) (lf 125351037140999) (lf 107763951239216) (lf 55528894341157)) (node (lf 121509793849485) (lf 112155286749228) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224444023323630321834) (lf 1135020364117213262) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3490125) (lf 90169349013516) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1253521) (lf 3506559) (lf 846761402273316884) (lf 1253521)) (node (lf 11879702673) (lf 918833285130780700) (lf 11879702673) (lf 11879702673)) (node (lf 14430134467) (lf 1080959575597416494) (lf 14430134467) (lf 14430134467)) (node (lf 8389599349) (lf 1022398488668962828) (lf 8389599349) (lf 8389599349))) (node (node (lf 14027202705) (lf 139646432804871) (lf 846777895082197014) (lf 14027202705)) (node (lf 1116994424494424216) (lf 98959536521246) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1117012018962432152) (lf 9372026952319524274228) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1139548161054703836) (lf 10335576090) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10404098780955983101962) (lf 136348368306230) (lf 882808891795603488) (lf 10404098780955983101962)) (node (lf 7896134315035445444742) (lf 125351037141022) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798918) (lf 8855401027962940342330) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375405) (lf 15235317828) (lf 3375405) (lf 3375405))) (node (node (lf 783718705347707014) (lf 1135024762768031830) (lf 14765457464) (lf 783718705347707014)) (node (lf 1695823) (lf 13825065004) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 16107044948) (lf 15906676941) (lf 15906676941)) (node (lf 3211609) (lf 108861046964236) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1138823) (lf 3539303) (lf 999881590177972238) (lf 1138823)) (node (lf 12416524453) (lf 1080987063388209159) (lf 14765555780) (lf 12416524453)) (node (lf 8191291231262545068174) (lf 1144037459110920236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718415) (lf 8855464093750886432854) (lf 17114718415) (lf 17114718415))) (node (node (lf 1155085) (lf 1089564) (lf 846777894947979284) (lf 1155085)) (node (lf 29140480991253) (lf 13690830876) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104419007622332438) (lf 7527109350565335220276) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121147447) (lf 124807187382286) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840614172431630340) (lf 1135002772535476270) (lf 846764701210902554) (lf 83418980840614172431630340)) (node (lf 17114292399) (lf 1144009971319816222) (lf 17114292399) (lf 17114292399)) (node (lf 53332287299617) (lf 1026938369496236086) (lf 53332287299617) (lf 53332287299617)) (node (lf 3514795) (lf 124807187562532) (lf 3514795) (lf 3514795))) (node (node (lf 1288047087694594062) (lf 927853682350473292) (lf 846777896021721124) (lf 1288047087694594062)) (node (lf 14564270277) (lf 1135030259721961502) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738601) (lf 8412643151291691417676) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408183) (lf 1859806) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1155205) (lf 3482023) (lf 6789140487533087719438) (lf 1155205)) (node (lf 11068532859376786292748) (lf 1144046255204073477) (lf 14496366680) (lf 11068532859376786292748)) (node (lf 101553310987325458780586000) (lf 918829986595913774) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132506990543024) (lf 131956831289446) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 81605370651179753903570950) (lf 112159112134686) (lf 118757188632596) (lf 81605370651179753903570950)) (node (lf 6936804533563976614036) (lf 14362001436) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 12080283700) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466164280) (lf 124809334915092) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1253401) (lf 1026919677798285317) (lf 120958896783386) (lf 1253401)) (node (lf 14161584323) (lf 138546787041310) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714764496) (lf 1117019159478976566) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195157) (lf 1022424879364341808) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 1026933973664432206) (lf 114360350015526) (lf 2617548835)) (node (lf 42336231399437) (lf 918829986595848236) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941731) (lf 8855446073854818779212) (lf 1941731) (lf 1941731)) (node (lf 3195205) (lf 846761401736445964) (lf 3195205) (lf 3195205)))) (node (node (node (lf 204817) (lf 3375485) (lf 107761669537806) (lf 204817)) (node (lf 131403519221903) (lf 138546786844700) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353681) (lf 7600977388355065577518) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007219) (lf 9298240002412830916708) (lf 2007219) (lf 2007219))) (node (node (lf 3288604689) (lf 112159112134700) (lf 990879889018322966) (lf 3288604689)) (node (lf 66524279136297) (lf 1117018059967332380) (lf 66524279136297) (lf 66524279136297)) (node (lf 103972048137830297584074776) (lf 139650057355316) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2089211) (lf 1022405086678351898) (lf 2089211) (lf 2089211))) (node (node (lf 12416393365) (lf 113258623778870) (lf 90170691190816) (lf 12416393365)) (node (lf 1026930679425286276) (lf 1117004865827602462) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731139018789) (lf 8855364999165921312826) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178785) (lf 15235219512) (lf 3178785) (lf 3178785))) (node (node (lf 810740302977712260) (lf 136347495596039) (lf 118759067680816) (lf 810740302977712260)) (node (lf 121510062301325) (lf 918836583665713196) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194637) (lf 131955220676686) (lf 7584194637) (lf 7584194637)) (node (lf 3244369) (lf 7674638245168773726220) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646745) (lf 9060384773) (lf 84672327663636) (lf 1646745)) (node (lf 1080961229026295952) (lf 1026919677798285340) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48933972369429) (lf 123156980039726) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566565) (lf 1022407284762116108) (lf 8389566565) (lf 8389566565))) (node (node (lf 1812111379) (lf 837765192095219717) (lf 828744801788035094) (lf 1812111379)) (node (lf 1414197357163397146) (lf 360478) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 138553499295948) (lf 1026922976333217846) (lf 138553499295948) (lf 138553499295948)) (node (lf 9335178535360133824700) (lf 1022408385615937568) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12483518610) (lf 918836587491065914) (lf 7674728328156437577760) (lf 12483518610)) (node (lf 8486466157489704943750) (lf 138546787287070) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 125356808634426) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522861) (lf 15235334214) (lf 3522861) (lf 3522861))) (node (node (lf 1035923583015338118) (lf 15301640197) (lf 13154877508) (lf 1035923583015338118)) (node (lf 12322920481182758551622) (lf 125351037141036) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523751535) (lf 1080987063388209236) (lf 8523751535) (lf 8523751535)) (node (lf 3318163) (lf 14899314700) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 999880490666328078) (lf 90119)) (node (lf 7046766631) (lf 16107217008) (lf 120960776110168) (lf 7046766631)) (node (lf 122609573945543) (lf 1035945568885194796) (lf 122609573945543) (lf 122609573945543)) (node (lf 7449927727) (lf 1135033558256894036) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812045835) (lf 95666571690012) (lf 999887088138846228) (lf 1812045835)) (node (lf 3691405347) (lf 131948911968284) (lf 3691405347) (lf 3691405347)) (node (lf 12544308436063486623764) (lf 138550143057966) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852433461) (lf 1022435872064864268) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161191059) (lf 95666437783598) (lf 108861718052886) (lf 14161191059)) (node (lf 103916399583387) (lf 810743593928343582) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553499295948) (lf 1080976068271767606) (lf 138553499295948) (lf 138553499295948)) (node (lf 210015244730478) (lf 1022425977802244128) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 18143888236557) (lf 12483338298) (lf 114359947362336) (lf 18143888236557)) (node (lf 7047028807) (lf 1080981565829988382) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243941) (lf 139650460008506) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506479) (lf 13959454800) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335435) (lf 3309929) (lf 990876589946519566) (lf 1335435)) (node (lf 3959775267) (lf 1117018059967332359) (lf 118760544075846) (lf 3959775267)) (node (lf 1712209) (lf 1144052852273938476) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 9372081014206750490710) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81000833945388945089052676) (lf 131950321729564) (lf 120958896734228) (lf 81000833945388945089052676)) (node (lf 11363716797751741415444) (lf 1144026463994478620) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 122610110881943) (lf 8264979113515059462196) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 15234875406) (lf 7986798647) (lf 7986798647))) (node (node (lf 98966046916740) (lf 918833288956182580) (lf 87971265249306) (lf 98966046916740)) (node (lf 1515697) (lf 1080962874132037662) (lf 1515697) (lf 1515697)) (node (lf 1585320401054597152) (lf 15301640246) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227913) (lf 15235055652) (lf 3227913) (lf 3227913))) (node (node (lf 18144022470673) (lf 13691297868) (lf 107763145932836) (lf 18144022470673)) (node (lf 5167996939) (lf 1135032458745249822) (lf 5167996939) (lf 5167996939)) (node (lf 909421) (lf 117661435084876) (lf 909421) (lf 909421)) (node (lf 3277113) (lf 6493893502061884063756) (lf 3277113) (lf 3277113)))) (node (node (node (lf 188423) (lf 3506547) (lf 846767998940528654) (lf 188423)) (node (lf 25841409253391) (lf 3624124444) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178595533) (lf 7527109347266800336942) (lf 132505178595533) (lf 132505178595533)) (node (lf 974947) (lf 138554572243056) (lf 974947) (lf 974947))) (node (node (lf 7600842263877932630150) (lf 245767) (lf 9932963860) (lf 7600842263877932630150)) (node (lf 9002857885867424645268) (lf 15033171996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882133) (lf 8412679166894570913844) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641107641) (lf 1022401787874983958) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2214797333) (lf 1116991672560844852) (lf 990906277566218266) (lf 2214797333)) (node (lf 55530505150531) (lf 963872580610506782) (lf 55530505150531) (lf 55530505150531)) (node (lf 1013430876934635680) (lf 7600977394952135344186) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211543) (lf 124806381764656) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 117656670355540) (lf 7231952435987167510576) (lf 12013838499)) (node (lf 100344827885064449117683724) (lf 837768490630152236) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056431) (lf 9298194953222417596492) (lf 2056431) (lf 2056431)) (node (lf 3211591) (lf 6493974566855176880140) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1253511) (lf 3506557) (lf 122055320993806) (lf 1253511)) (node (lf 8781442908838841073806) (lf 117653515894812) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8855446076609906933904) (lf 8855355985369596788782) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056419) (lf 9298240003512342544486) (lf 2056419) (lf 2056419))) (node (node (lf 11879456911) (lf 125353251864620) (lf 846767999477399574) (lf 11879456911)) (node (lf 11511308765289750265880) (lf 1144040757645852700) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136903762043081) (lf 9150611980239078457396) (lf 136903762043081) (lf 136903762043081)) (node (lf 208915598884980) (lf 1022425977399590938) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 7969822190145161576596) (lf 1089590) (lf 7969786161343779700768) (lf 7969822190145161576596)) (node (lf 56630687948871) (lf 13825064990) (lf 56630687948871) (lf 56630687948871)) (node (lf 1099008066820260036) (lf 1008908577555513402) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3522851) (lf 1859772) (lf 3522851) (lf 3522851))) (node (node (lf 1368103) (lf 14362001413) (lf 972880885953790008) (lf 1368103)) (node (lf 130306960629901) (lf 1135009369000722476) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501005) (lf 14362001492) (lf 8389501005) (lf 8389501005)) (node (lf 3424597) (lf 120958896668684) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548875) (lf 3457381) (lf 6493929531958414721038) (lf 548875)) (node (lf 3825606697) (lf 16912449541) (lf 1818812) (lf 3825606697)) (node (lf 122609573945487) (lf 15435874348) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175194343) (lf 125358687682646) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 8925921308) (lf 7969732111551181389844) (lf 11476770955)) (node (lf 12148170899) (lf 12482723868) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 9371981913024715604014) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 15234859020) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 11677319175) (lf 118757322850326) (lf 12013756563)) (node (lf 16980091067) (lf 95663149137950) (lf 16980091067) (lf 16980091067)) (node (lf 140202699579599) (lf 1026933971449659446) (lf 140202699579599) (lf 140202699579599)) (node (lf 1148555360443678942) (lf 124805308022816) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1279039888305635340) (lf 1026922978548154426) (lf 14899478560) (lf 1279039888305635340)) (node (lf 5973352521) (lf 15301640222) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642343) (lf 9150611983537613340730) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309873) (lf 124809066119256) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3506539) (lf 6789122473134578204686) (lf 1597603)) (node (lf 12550758539) (lf 1144039658134208519) (lf 972891875701358672) (lf 12550758539)) (node (lf 53331750412305) (lf 810743596075876398) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507191877809) (lf 138553498501216) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 79174300680324) (lf 139646903238684) (lf 7969876226739257507860) (lf 79174300680324)) (node (lf 103915996995733) (lf 117653516222492) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609976631447) (lf 9371783757939645825076) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130775) (lf 1022405086275698708) (lf 16712130775) (lf 16712130775))) (node (node (lf 84022336846697872777953286) (lf 98964972666932) (lf 990888685379911706) (lf 84022336846697872777953286)) (node (lf 12685090977) (lf 112155286749214) (lf 12685090977) (lf 12685090977)) (node (lf 123710025179345) (lf 16912449590) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195149) (lf 1022424878693253158) (lf 3195149) (lf 3195149))) (node (node (lf 10625473221738958618640) (lf 1144026463994478597) (lf 792724800862027814) (lf 10625473221738958618640)) (node (lf 13758980291) (lf 1135039055815114782) (lf 13758980291) (lf 13758980291)) (node (lf 909411) (lf 123158993305676) (lf 909411) (lf 909411)) (node (lf 3440955) (lf 846758103201513484) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3408249) (lf 999895883829346318) (lf 1237127)) (node (lf 11142328842320922066958) (lf 5637390364) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 132505178595473) (lf 102266258800686) (lf 132505178595473) (lf 132505178595473)) (node (lf 811059) (lf 139654889193596) (lf 811059) (lf 811059))) (node (node (lf 1140973581) (lf 139646903238686) (lf 7969687076654419230742) (lf 1140973581)) (node (lf 30239992635415) (lf 16643981340) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 9371909858729212428340) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531563521802424) (lf 1022425977131155478) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5972959257) (lf 1144013270325116980) (lf 118757591285786) (lf 5972959257)) (node (lf 55531042086981) (lf 1116994970222805022) (lf 55531042086981) (lf 55531042086981)) (node (lf 811075) (lf 8855355991966666555450) (lf 811075) (lf 811075)) (node (lf 3162395) (lf 16845766704) (lf 3162395) (lf 3162395))) (node (node (lf 55528357404707) (lf 123154228576340) (lf 103365905023024) (lf 55528357404707)) (node (lf 121510062301387) (lf 1008905279020367916) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859755) (lf 9372081008709192351820) (lf 1859755) (lf 1859755)) (node (lf 3375437) (lf 990879888347234316) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1253509) (lf 3408255) (lf 6789077440436839301140) (lf 1253509)) (node (lf 11216124826914795094032) (lf 138546786959388) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5704933443) (lf 9371873826633658515502) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 9298276037806919712880) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 138547391594540) (lf 6789194535126662774806) (lf 14026940557)) (node (lf 16711622837) (lf 1144050653250650140) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454570696) (lf 9298194940028278063156) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104664527069) (lf 1022435873004388378) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 32437673615379) (lf 126452763508790) (lf 7969822190140798730272) (lf 32437673615379)) (node (lf 98531217821735768226848774) (lf 117653516222494) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074083391570215076) (lf 1144016568389894202) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227943) (lf 124807723941956) (lf 3227943) (lf 3227943))) (node (node (lf 56628540203047) (lf 1080981565829988357) (lf 108863999754296) (lf 56628540203047)) (node (lf 8707854109071898132620) (lf 1035940071326973996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980517101) (lf 15033172052) (lf 16980517101) (lf 16980517101)) (node (lf 3490135) (lf 7674728317161321299980) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 7674521152677973508110) (lf 1204357)) (node (lf 11879653543) (lf 17046741118) (lf 7969930296323065118788) (lf 11879653543)) (node (lf 122609439662223) (lf 17046683692) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114718439) (lf 138552827412566) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624270987) (lf 8926167068) (lf 846773496901402644) (lf 13624270987)) (node (lf 1482805) (lf 1144016568389681180) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713788950) (lf 918833285130797108) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523817079) (lf 1022405085873045518) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801187861) (lf 1080959575597105157) (lf 10067181590) (lf 46732801187861)) (node (lf 1532079) (lf 1080959575597105182) (lf 1532079) (lf 1532079)) (node (lf 1144037465621446862) (lf 123151745450038) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3416479) (lf 1022408385884373028) (lf 3416479) (lf 3416479))) (node (node (lf 18144022454287) (lf 1135009369605242938) (lf 91270471270436) (lf 18144022454287)) (node (lf 14027399367) (lf 16912449566) (lf 14027399367) (lf 14027399367)) (node (lf 62129454227529) (lf 9298276008120105762874) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473717) (lf 1802339) (lf 3473717) (lf 3473717)))) (node (node (node (lf 172037) (lf 3408241) (lf 999887087736193038) (lf 172037)) (node (lf 26941055082509) (lf 1144040758115811430) (lf 120960775422040) (lf 26941055082509)) (node (lf 62127843418129) (lf 8412526041208705155118) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919390896) (lf 136354743648356) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1171471) (lf 9060139038) (lf 990906277163565076) (lf 1171471)) (node (lf 101716973625493) (lf 136347495596060) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 9371864822732938641460) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 1022425976996937748) (lf 2039929) (lf 2039929))) (node (node (lf 963853893275631750) (lf 12080685108) (lf 101165404979226) (lf 963853893275631750)) (node (lf 1597507) (lf 125351036895262) (lf 1597507) (lf 1597507)) (node (lf 123709890961569) (lf 1135030259721961526) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211535) (lf 11140882470) (lf 3211535) (lf 3211535))) (node (node (lf 15100813465) (lf 13825064965) (lf 120958896881702) (lf 15100813465)) (node (lf 927853687049044106) (lf 1144052852273938462) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 614443) (lf 136353133035596) (lf 614443) (lf 614443)) (node (lf 3350935) (lf 81373255860236) (lf 3350935) (lf 3350935)))) (node (node (node (lf 204805) (lf 3539321) (lf 122058408312846) (lf 204805)) (node (lf 11879702695) (lf 126450682544156) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 9150422825756193669166) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056437) (lf 8855473106447699329120) (lf 2056437) (lf 2056437))) (node (node (lf 2214731789) (lf 3624239109) (lf 6789122477532624715798) (lf 2214731789)) (node (lf 1515577) (lf 1080987063388209180) (lf 1515577) (lf 1515577)) (node (lf 66526963769369) (lf 131953475846196) (lf 66526963769369) (lf 66526963769369)) (node (lf 1040507) (lf 124804636934166) (lf 1040507) (lf 1040507))) (node (node (lf 12416393367) (lf 112159112134710) (lf 10335617050) (lf 12416393367)) (node (lf 125907840344261) (lf 1026932871938015262) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859779) (lf 927843783457488954) (lf 1859779) (lf 1859779)) (node (lf 3522845) (lf 1022435875017654328) (lf 3522845) (lf 3522845))) (node (node (lf 88253503491431971867082756) (lf 126452763508820) (lf 108863462883376) (lf 88253503491431971867082756)) (node (lf 121510062301381) (lf 117653515976748) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 123159127523406) (lf 1941613) (lf 1941613)) (node (lf 3457359) (lf 846767998806310924) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384593) (lf 3539327) (lf 7969687075554907602964) (lf 1384593)) (node (lf 16174686383) (lf 963869282075574300) (lf 16174686383) (lf 16174686383)) (node (lf 14430134419) (lf 1135002771931168814) (lf 14430134419) (lf 14430134419)) (node (lf 8121131109) (lf 1022399588180606988) (lf 8121131109) (lf 8121131109))) (node (node (lf 7674638256168252850316) (lf 810743599364210734) (lf 7674674279463350894614) (lf 7674638256168252850316)) (node (lf 1531963) (lf 3624239134) (lf 1531963) (lf 1531963)) (node (lf 9150593986187843141784) (lf 9372080995515052818484) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1139548161054703804) (lf 15234973722) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10404224882845061103626) (lf 138547391594550) (lf 120958896832544) (lf 10404224882845061103626)) (node (lf 8486430125394151096454) (lf 126450682986526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798886) (lf 9298122885732774887482) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440941) (lf 1022431477910601798) (lf 3440941) (lf 3440941))) (node (node (lf 8486285992611741450374) (lf 1135024762163740679) (lf 14899675192) (lf 8486285992611741450374)) (node (lf 44535523139655) (lf 1080977167783411756) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484301) (lf 16643981396) (lf 16980484301) (lf 16980484301)) (node (lf 3227993) (lf 114358605185036) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 82472901722126) (lf 1204359)) (node (lf 12416589993) (lf 1035953267547095140) (lf 14899773508) (lf 12416589993)) (node (lf 8781587041621250719886) (lf 1080990361923141676) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718383) (lf 8855473100950141190230) (lf 17114718383) (lf 17114718383))) (node (node (lf 42333143932939) (lf 229383) (lf 7969822183543728963604) (lf 42333143932939)) (node (lf 31339638464533) (lf 1008918473160097820) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110882003) (lf 7600896326860307644468) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800679) (lf 1022431474152505358) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516071190675) (lf 1144009971319816197) (lf 7674566195271317061658) (lf 99516071190675)) (node (lf 17047175342) (lf 98959670804510) (lf 17047175342) (lf 17047175342)) (node (lf 193520556769360) (lf 1035945568885194806) (lf 193520556769360) (lf 193520556769360)) (node (lf 3547567) (lf 1022425978070679588) (lf 3547567) (lf 3547567))) (node (node (lf 1288047087694561294) (lf 112155823800325) (lf 7231952429390097743908) (lf 1288047087694561294)) (node (lf 14564335817) (lf 1144037459110920222) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642313) (lf 8855365009061525962828) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424567) (lf 2056414) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1220741) (lf 3359091) (lf 846766899428884494) (lf 1220741)) (node (lf 11068532857727317475340) (lf 1144046255673950320) (lf 1818844) (lf 11068532857727317475340)) (node (lf 101553901283135817486237712) (lf 11677384750) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974965) (lf 136354877866086) (lf 974965) (lf 974965))) (node (node (lf 81605370723237347941498886) (lf 8926167070) (lf 122060555845652) (lf 81605370723237347941498886)) (node (lf 9002857885867424759972) (lf 1035945568885194780) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061472918) (lf 1026919677798547508) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466033208) (lf 124804502716436) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1677910037) (lf 1026919680013271092) (lf 122058408411162) (lf 1677910037)) (node (lf 13624729795) (lf 139646432886814) (lf 13624729795) (lf 13624729795)) (node (lf 8302034753247350751392) (lf 1144040757645852726) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227925) (lf 1022425978875985968) (lf 3227925) (lf 3227925))) (node (node (lf 3422855203) (lf 1080977167783411717) (lf 118758396592166) (lf 3422855203)) (node (lf 44535388872717) (lf 95663149137964) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056429) (lf 8486529206778466173004) (lf 2056429) (lf 2056429)) (node (lf 3227973) (lf 7969687071156861091852) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598033) (lf 3391869) (lf 108861181181966) (lf 598033)) (node (lf 11745452199) (lf 139646432690204) (lf 11745452199) (lf 11745452199)) (node (lf 8855446076609906966728) (lf 918829987132964910) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056439) (lf 9372026978707803340900) (lf 2056439) (lf 2056439))) (node (node (lf 5436088337) (lf 8926167084) (lf 999887088273063958) (lf 5436088337)) (node (lf 66524279136281) (lf 1144039658134208540) (lf 66524279136281) (lf 66524279136281)) (node (lf 103972048137830297449857048) (lf 8412724202890844700724) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056379) (lf 1022407285701640218) (lf 2056379) (lf 2056379))) (node (node (lf 14563877013) (lf 113258757996598) (lf 7969741125347505913888) (lf 14563877013)) (node (lf 1026932878448541828) (lf 1135019264605519902) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304280644) (lf 9150512904345811009594) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211553) (lf 124807858847814) (lf 3211553) (lf 3211553))) (node (node (lf 1026913085091496068) (lf 138546787287045) (lf 14765391920) (lf 1026913085091496068)) (node (lf 130306155323533) (lf 963872580610506796) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194605) (lf 136353267253326) (lf 7584194605) (lf 7584194605)) (node (lf 3260753) (lf 96766418878476) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1646761) (lf 139647037456389) (lf 6789122476433113088020) (lf 1646761)) (node (lf 1466419) (lf 1144013269854748700) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 125356003328046) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566549) (lf 1022418279878557708) (lf 8389566549) (lf 8389566549))) (node (node (lf 1812127763) (lf 837765197128482862) (lf 101165136543766) (lf 1812127763)) (node (lf 11585104749883086422042) (lf 131948911886366) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15034196172) (lf 927853678659469366) (lf 15034196172) (lf 15034196172)) (node (lf 2089087) (lf 1022413883174158368) (lf 2089087) (lf 2089087))) (node (node (lf 12483518602) (lf 102263507550266) (lf 7969876233336327274528) (lf 12483518602)) (node (lf 1646665) (lf 139646433132574) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846534) (lf 126456320278586) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359023) (lf 1022435876628267088) (lf 3359023) (lf 3359023))) (node (node (lf 1384489) (lf 15301910628) (lf 120959568150598) (lf 1384489)) (node (lf 12322920481182758551566) (lf 131948912214060) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584211023) (lf 1144037459110920276) (lf 7584211023) (lf 7584211023)) (node (lf 3375457) (lf 9396092940) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155655) (lf 3375461) (lf 666610817155891214) (lf 155655)) (node (lf 3288670245) (lf 16107044871) (lf 14497054808) (lf 3288670245)) (node (lf 131405666967751) (lf 1080981565829988396) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735119) (lf 1117024657037197396) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812062219) (lf 98959536390149) (lf 87970862596116) (lf 1812062219)) (node (lf 3691405331) (lf 136347495350300) (lf 3691405331) (lf 3691405331)) (node (lf 102762974708232082422267924) (lf 139649654702126) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980582645) (lf 124809334849548) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403111059) (lf 963865983540641797) (lf 990906277297782806) (lf 10403111059)) (node (lf 12550758555) (lf 95661135872030) (lf 12550758555) (lf 12550758555)) (node (lf 123710025162959) (lf 1135019264605519926) (lf 123710025162959) (lf 123710025162959)) (node (lf 1720444884832141422) (lf 1022431475360464928) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 15944730714125) (lf 1008908577555300357) (lf 118757993938976) (lf 15944730714125)) (node (lf 5436416069) (lf 1117010363385823262) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 8855446063959214129210) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522863) (lf 15235416144) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597579) (lf 3359083) (lf 84671925010446) (lf 1597579)) (node (lf 3959775243) (lf 1135032459349426276) (lf 14765572166) (lf 3959775243)) (node (lf 53331750412365) (lf 6862999539014284247086) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992432) (lf 125359358771296) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81000834017446539126980612) (lf 136348368306204) (lf 122058408362004) (lf 81000834017446539126980612)) (node (lf 101716973740197) (lf 13825064988) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 8855274923874838855732) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 16845488142) (lf 7986667575) (lf 7986667575))) (node (node (lf 98966248267908) (lf 927840484519739397) (lf 846766900234190874) (lf 98966248267908)) (node (lf 1515681) (lf 1135006070465789982) (lf 1515681) (lf 1515681)) (node (lf 123710025212121) (lf 15435874358) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260681) (lf 1022413883576811558) (lf 3260681) (lf 3260681))) (node (node (lf 53328528793629) (lf 1080976069681348684) (lf 118758262374436) (lf 53328528793629)) (node (lf 5302214723) (lf 1144039658134208542) (lf 5302214723) (lf 5302214723)) (node (lf 893027) (lf 8412679180088710447180) (lf 893027) (lf 893027)) (node (lf 3309881) (lf 7969633027961332547596) (lf 3309881) (lf 3309881)))) (node (node (node (lf 319495) (lf 3539315) (lf 91268994875406) (lf 319495)) (node (lf 11142328842871013457958) (lf 102258473943068) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 132505178595529) (lf 7600896323561772761134) (lf 132505178595529) (lf 132505178595529)) (node (lf 974931) (lf 139654083887216) (lf 974931) (lf 974931))) (node (node (lf 927837190414786694) (lf 1105950) (lf 6493947550754970746902) (lf 927837190414786694)) (node (lf 31339772796967) (lf 15301640220) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348809) (lf 8486466143189543338036) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905708437720) (lf 1022405086409916438) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3825410069) (lf 1116991671687872519) (lf 999913476820959258) (lf 3825410069)) (node (lf 55531042021443) (lf 12482723870) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859683) (lf 112162668904506) (lf 1859683) (lf 1859683)) (node (lf 3227927) (lf 11811971120) (lf 3227927) (lf 3227927))) (node (node (lf 11476983971) (lf 688133) (lf 101166881374256) (lf 11476983971)) (node (lf 12249124497688531386380) (lf 927840484519739436) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958091) (lf 9371981929517390020684) (lf 1958091) (lf 1958091)) (node (lf 3227975) (lf 846764700271378444) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1384583) (lf 3539325) (lf 14899331086) (lf 1384583)) (node (lf 1450033) (lf 360476) (lf 1450033) (lf 1450033)) (node (lf 8855446076609772716176) (lf 9298077843139431333934) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056403) (lf 9372026979807314968678) (lf 2056403) (lf 2056403))) (node (node (lf 14026940559) (lf 126452763508780) (lf 7305658333195195957270) (lf 14026940559)) (node (lf 11511308765289616048152) (lf 1117024657037197340) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043033) (lf 9371972909123995729972) (lf 136903762043033) (lf 136903762043033)) (node (lf 208915598884972) (lf 936833391532834842) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1269787) (lf 123154362794038) (lf 990888685782564896) (lf 1269787)) (node (lf 98530627489893313900199942) (lf 1035941170838618142) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099008066820260004) (lf 1026922976333430842) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227941) (lf 2056380) (lf 3227941) (lf 3227941))) (node (node (lf 30239724216359) (lf 14362386518) (lf 120958897029176) (lf 30239724216359)) (node (lf 8707854109071898132676) (lf 13690830892) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389500973) (lf 1080981565829988436) (lf 8389500973) (lf 8389500973)) (node (lf 3490133) (lf 122058408296460) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286739) (lf 3506533) (lf 6789077437138304417806) (lf 286739)) (node (lf 7046832169) (lf 16912523388) (lf 1540200) (lf 7046832169)) (node (lf 131405666967695) (lf 16107044908) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114734831) (lf 126458199326806) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624254603) (lf 102263507337244) (lf 990882087907393556) (lf 13624254603)) (node (lf 12550824099) (lf 1080966172666970140) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587207) (lf 9372026949020989390894) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549813) (lf 1022398488803180558) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161240211) (lf 1026916379263352837) (lf 14765178902) (lf 14161240211)) (node (lf 139100906021045) (lf 963865983540641822) (lf 139100906021045) (lf 139100906021045)) (node (lf 123160269340878) (lf 1135020364117164086) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162371) (lf 10738229280) (lf 3162371) (lf 3162371))) (node (node (lf 1279038238836817932) (lf 1035930177802911802) (lf 10738270240) (lf 1279038238836817932)) (node (lf 7047094345) (lf 15435874334) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243913) (lf 9371972912422530613306) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375413) (lf 14496325720) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 7674566188674247294990) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 1144039658738401380) (lf 14765654096) (lf 837765199679471754)) (node (lf 62127843434513) (lf 7896017207143898185774) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057660081) (lf 139653010145376) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 918813498284261508) (lf 95666571690014) (lf 990899680093700116) (lf 918813498284261508)) (node (lf 99517816152213) (lf 688156) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068487) (lf 112162266251316) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783975) (lf 1022413882368851988) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517438318590189256710) (lf 963869282075574277) (lf 999895884634652698) (lf 84023517438318590189256710)) (node (lf 12685025441) (lf 113254932594718) (lf 12685025441) (lf 12685025441)) (node (lf 123710025179297) (lf 17046683702) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244301) (lf 1022425978204897318) (lf 3244301) (lf 3244301))) (node (node (lf 87046200935750735069642768) (lf 1144026464464650316) (lf 96768163708966) (lf 87046200935750735069642768)) (node (lf 13758980235) (lf 1144046255204073502) (lf 13758980235) (lf 13758980235)) (node (lf 909387) (lf 125358016593996) (lf 909387) (lf 909387)) (node (lf 3473723) (lf 7969660049559096819724) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3424633) (lf 96766553096206) (lf 1368199)) (node (lf 97318524510375) (lf 117653515780124) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085556937) (lf 8264979110216524578862) (lf 123709085556937) (lf 123709085556937)) (node (lf 679987) (lf 8486529217773582450784) (lf 679987) (lf 679987))) (node (node (lf 2214731791) (lf 95666437472300) (lf 990876590483390486) (lf 2214731791)) (node (lf 11437512781245968695334) (lf 16912449564) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 53332287332377) (lf 123157382692916) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905708208312) (lf 1022431474689376278) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5973155865) (lf 1144013269854748679) (lf 14765211674) (lf 5973155865)) (node (lf 97926090784102505085681668) (lf 1135009369000722462) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811043) (lf 9150503897146556252218) (lf 811043) (lf 811043)) (node (lf 3195163) (lf 124807187726392) (lf 3195163) (lf 3195163))) (node (node (lf 55528894275619) (lf 125351037140997) (lf 12617908272) (lf 55528894275619)) (node (lf 114912724082829) (lf 1080962874132037676) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056363) (lf 13825114190) (lf 2056363) (lf 2056363)) (node (lf 3440973) (lf 87970325725196) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1384581) (lf 3441023) (lf 846759203250028564) (lf 1384581)) (node (lf 11216124826914660876304) (lf 139646432804892) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5704933395) (lf 11677630510) (lf 5704933395) (lf 5704933395)) (node (lf 9224480056518695862450) (lf 9372081028500401651824) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879587985) (lf 139646432804869) (lf 999895884366217238) (lf 11879587985)) (node (lf 16711622825) (lf 1144052852273938460) (lf 16711622825) (lf 16711622825)) (node (lf 1008925627905540248) (lf 9371981916323250487348) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 139104664395965) (lf 124809334964250) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 32437673615371) (lf 131950321729590) (lf 999900283083882528) (lf 32437673615371)) (node (lf 127008023044291) (lf 688158) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 117660227125306) (lf 1892455) (lf 1892455)) (node (lf 3260711) (lf 107760394764356) (lf 3260711) (lf 3260711))) (node (node (lf 88858040197222780681601030) (lf 1080981567239487574) (lf 114361557975096) (lf 88858040197222780681601030)) (node (lf 8707854107422429315212) (lf 1080976068271767596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177933) (lf 15301640276) (lf 16175177933) (lf 16175177933)) (node (lf 3539287) (lf 990899679556829196) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 7969669057857863204878) (lf 1335429)) (node (lf 12416524455) (lf 17046683655) (lf 936856481612562500) (lf 12416524455)) (node (lf 131406606491791) (lf 1026943867054456876) (lf 131406606491791) (lf 131406606491791)) (node (lf 16040911055) (lf 139652339056726) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 117656670355484) (lf 990888684977258516) (lf 11476885643)) (node (lf 31339638579237) (lf 927853678659469340) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511405016791359471638) (lf 12080037940) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147495) (lf 1022407284896333838) (lf 8121147495) (lf 8121147495))) (node (node (lf 83417800140907063963435012) (lf 1080959577006932014) (lf 6493974574551758274586) (lf 83417800140907063963435012)) (node (lf 2089147) (lf 1116988373152940062) (lf 2089147) (lf 2089147)) (node (lf 139652943757518) (lf 138546787287094) (lf 139652943757518) (lf 139652943757518)) (node (lf 3449251) (lf 1022413883442593828) (lf 3449251) (lf 3449251))) (node (node (lf 18144022421519) (lf 1144016568389681157) (lf 6789194542823244169252) (lf 18144022421519)) (node (lf 14564270279) (lf 17046683678) (lf 14564270279) (lf 14564270279)) (node (lf 62129454227497) (lf 9372062984415078187066) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506485) (lf 1859804) (lf 3506485) (lf 3506485)))) (node (node (node (lf 303109) (lf 3441009) (lf 87970459942926) (lf 303109)) (node (lf 11068532859376786292772) (lf 1144040757645852679) (lf 14765719640) (lf 11068532859376786292772)) (node (lf 62128917192777) (lf 8486313017503677579310) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919390896) (lf 138553766936676) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 43433863667727) (lf 102263507337246) (lf 114359142055956) (lf 43433863667727)) (node (lf 134702591025317) (lf 138546787287068) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 113261777895476) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66527500640313) (lf 1022431474555158548) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 117657945956486) (lf 12080021511) (lf 882808891392950298) (lf 117657945956486)) (node (lf 4765294659) (lf 126450682740766) (lf 4765294659) (lf 4765294659)) (node (lf 123709890896033) (lf 1117018059967332406) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244303) (lf 15235072038) (lf 3244303) (lf 3244303))) (node (node (lf 15100813457) (lf 13825515598) (lf 12617826342) (lf 15100813457)) (node (lf 1679437) (lf 810743593928343596) (lf 1679437) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 138552156323916) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3547567) (lf 7969669056758351577100) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335877) (lf 3187075) (lf 12617629710) (lf 335877)) (node (lf 97318524477583) (lf 131948911771676) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178579089) (lf 9297996778346138517550) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007267) (lf 9298194966416557129828) (lf 2007267) (lf 2007267))) (node (node (lf 3288473613) (lf 8925921324) (lf 7674566193072293806102) (lf 3288473613)) (node (lf 31339772813353) (lf 1035953265466703900) (lf 31339772813353) (lf 31339772813353)) (node (lf 103971162662587912732344344) (lf 136351522422836) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007675) (lf 10067140630) (lf 1007675) (lf 1007675))) (node (node (lf 14563877015) (lf 112159246352438) (lf 6125057710773940551712) (lf 14563877015)) (node (lf 918844288368394372) (lf 1035940071326973982) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859747) (lf 113262180548666) (lf 1859747) (lf 1859747)) (node (lf 3408159) (lf 124806918635576) (lf 3408159) (lf 3408159))) (node (node (lf 88255274378863047984037892) (lf 131950321729620) (lf 990906279042613296) (lf 88255274378863047984037892)) (node (lf 114912724033677) (lf 442412) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194661) (lf 125358150811726) (lf 7584194661) (lf 7584194661)) (node (lf 3490127) (lf 91268860657676) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1646737) (lf 9060139013) (lf 990876590349172756) (lf 1646737)) (node (lf 16174686377) (lf 12080021532) (lf 16174686377) (lf 16174686377)) (node (lf 117661905731730) (lf 117659421818926) (lf 117661905731730) (lf 117661905731730)) (node (lf 8121131093) (lf 1022401787203895308) (lf 8121131093) (lf 8121131093))) (node (node (lf 1204243) (lf 95661135872005) (lf 7969822184643240591382) (lf 1204243)) (node (lf 1414197357163462698) (lf 102258474057758) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1117015867454455960) (lf 918836583665713206) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1139548161054572732) (lf 16845586458) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 102264984453258) (lf 138546787041287) (lf 122058408460320) (lf 102264984453258)) (node (lf 8486466154191170060422) (lf 131948912214046) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563297027211302) (lf 9371909862027747311674) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457325) (lf 1022435875957178438) (lf 3457325) (lf 3457325))) (node (node (lf 1035920284480454790) (lf 1144031961552699399) (lf 120959433932868) (lf 1035920284480454790)) (node (lf 44535523106831) (lf 1144027563506122796) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 16912449620) (lf 1957999) (lf 1957999)) (node (lf 3277145) (lf 118756651761676) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 6493947546356924235790) (lf 1335431)) (node (lf 3154485291) (lf 1080989263820882020) (lf 13154189380) (lf 3154485291)) (node (lf 8781650092566125297806) (lf 1117019159478976556) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040714415) (lf 9150621006130030886998) (lf 16040714415) (lf 16040714415))) (node (node (lf 42333143965709) (lf 123154228576284) (lf 101165002326036) (lf 42333143965709)) (node (lf 11363716797751741530148) (lf 1026932871938015260) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 119311441748119) (lf 837768492375031860) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 1022435872199081998) (lf 8523800663) (lf 8523800663))) (node (node (lf 810731505810817156) (lf 1144009971790233646) (lf 7969714100451206758426) (lf 810731505810817156)) (node (lf 1548473) (lf 837768490630152222) (lf 1548473) (lf 1548473)) (node (lf 1585320401054597152) (lf 1117010363385823286) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3383707) (lf 1022431475628900388) (lf 3383707) (lf 3383707))) (node (node (lf 1288046537603203086) (lf 112159112200268) (lf 120958896865316) (lf 1288046537603203086)) (node (lf 1663051) (lf 1035953265466703902) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 9371873843126332932172) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473719) (lf 1859688) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1351813) (lf 3391859) (lf 7231862345302922264590) (lf 1351813)) (node (lf 1433647) (lf 2953035804) (lf 1802344) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 1008901980485500974) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958563) (lf 138553901154406) (lf 958563) (lf 958563))) (node (node (lf 113811198713999) (lf 117653515780101) (lf 120956212019220) (lf 113811198713999)) (node (lf 9002857885867424759956) (lf 1080981565829988380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 1080962874132299828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643491687329514818043960) (lf 9932922900) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2214797335) (lf 1026919677798285319) (lf 103364428627994) (lf 2214797335)) (node (lf 14161600707) (lf 918836583665713182) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714764448) (lf 1135039055815114806) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277077) (lf 1022431476434206768) (lf 3277077) (lf 3277077))) (node (node (lf 87650737709102135901454371) (lf 1135020364117164039) (lf 14765309990) (lf 87650737709102135901454371)) (node (lf 59928820162573) (lf 11677319212) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941707) (lf 8855464088253328293964) (lf 1941707) (lf 1941707)) (node (lf 3260741) (lf 990876589812301836) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79791760605869320014184452) (lf 3416479) (lf 114358739402766) (lf 79791760605869320014184452)) (node (lf 11745452175) (lf 3624239132) (lf 11745452175) (lf 11745452175)) (node (lf 8265082710607389065360) (lf 112161863598126) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023651) (lf 9298276031209849946212) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 117653515894791) (lf 87970996813846) (lf 5436219409)) (node (lf 66524279119897) (lf 1080990361923141660) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709622509769) (lf 9371954894725486215220) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072701) (lf 1022413882771505178) (lf 2072701) (lf 2072701))) (node (node (lf 12416458905) (lf 5637586949) (lf 747685506053357600) (lf 12416458905)) (node (lf 1026932878649892996) (lf 1144026463994478622) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076773038304280612) (lf 9298086856935755857978) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244321) (lf 15235514556) (lf 3244321) (lf 3244321))) (node (node (lf 8412526037914533249156) (lf 138547391594580) (lf 14899609648) (lf 8412526037914533249156)) (node (lf 130306960629957) (lf 12482723884) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389501029) (lf 138552290541646) (lf 8389501029) (lf 8389501029)) (node (lf 3342673) (lf 7231952416195958210572) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7379454317793767374980) (lf 2953019397) (lf 846764700808249364) (lf 7379454317793767374980)) (node (lf 3691421747) (lf 117653515976732) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 126455514972206) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566517) (lf 124807187365900) (lf 8389566517) (lf 8389566517))) (node (node (lf 10134659219) (lf 837765197262700590) (lf 120958896750614) (lf 10134659219)) (node (lf 11585104749883086422042) (lf 136347495268382) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16913268957) (lf 13690830902) (lf 16913268957) (lf 16913268957)) (node (lf 1720444884832141422) (lf 1022418281220735008) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 102264984453258) (lf 963872580610506757) (lf 107762877497376) (lf 102264984453258)) (node (lf 4899528773) (lf 14362001438) (lf 4899528773) (lf 4899528773)) (node (lf 1108016365720846502) (lf 131953878499386) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408175) (lf 124809335406672) (lf 3408175) (lf 3408175))) (node (node (lf 2751782949) (lf 15435874309) (lf 13289095238) (lf 2751782949)) (node (lf 12322920481182758518798) (lf 138546787287084) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584210991) (lf 1080989262411497556) (lf 7584210991) (lf 7584210991)) (node (lf 3408225) (lf 5903624714399380570126) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p31707 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a0a43cc67b0dc7177c0f4c6d30dc500c601f8317119a005403680610266004c03580c100de005c0f986d3007a00c400c804100e225ac43c892111f2235c459896d0bbe182410f81d30d3a4dcc0f48a2b0c22256c1ba80b7207a40fc805904120020c8c18f813d06fe3e8c952903a94574b149b848cd802a01b40308133002601ac060806f002e07cc01f891f129a28ac4bc88cd11e228d40e981ed26e54d862a99360a6e7464487090390646065c8ab53718ee64dbe11b936d84ce18ca871d19b21c60b2c8c8536b8f2a1dde41d8776a6d3468c855829d23d14d9e01d804108a60fc29b2c1871db51b9636986e4a4a3088c928536382560d9487353618d564d0a9afc267048d4d768438fcf030e4492956c1d32345446e30884490c6d3f1e306863290d31b8c95688688fab20ec3ea4fbb9f763f1c0c3911a9f77060c0c48fbaa6b7088c140935985ee4a1694287a8a67700f401f933aa6af1b5c11182f6a6ab0a7c406c80d10761e528cac1ed23294d4e40588510ee94d462ba931905ed4d3e2e48636a69b4aac3d75277a4ee19429a5c5070a854aee30286a503da4aec125477d90d61df29a4c1d31e354d1e0ff8f32a053010490f4fc38c2211243184fa39f8600ec01f8fa301aa40a27e1c03b007e033c0668fc2a68b074c8c853438c1a15fa9a0c6ad09c21b1a99fc61304ea18ca99ec5510d12159299dc2ed05814ce641d880c8e4b2124392805e8ec71f7c0d787b50ec54c3e987805ea66f202c4288860a66b055403f425584aa07d2999c7f10e87215c3a1533189d601fa32ec15f0cb920fe42f883f0ca14c7698e8746a65f1fcc39dc8590e754cb62808f98a6571d7c0d9532981f204ba993c15702654a6e0d6872da5361cb2992c37708454c8e22d807e8f3b21443ce53218d06210642888410ca11e4642f8790a63f1d6c399c8570e654c76424875ea6370c94365531990321eba98bc8590e594c560b0865d81de01fa2e2c5c50c66195432e83250d914c4e3f08484a62349543cd472780be1c9c3fb530fa61e1c923fac7f5261f21243ed476790921d9a517ca2b145e01fa0bec16300fd05ee0be802302f54c3613c827700fd4c2e36b8802a6031a9c98047eb90a21faa3ebc8050fad4c260b1821d01e601fa983c7b70f654c163cf881990762062959c6d7256521a643487a90e031b54380864905ed4c0e939885a8fff217c3ff52b58a964ad2980c12b05a54bfe1b28572a5fb02440bc46f58bda1bd297dc3ab07cd4be621286308e9b215c3a652f78ec24bd6393805e8f4721243d147a78ff61e9a38fc71f0ee54bce2f78630a5e3184c31b482b905616da977c60f0e194bb6358870c8e2b1c5442e52e3a5c61faa382c6d50e094bae03b807b0371200e35087028e371c6c40152a380be4a8c17352e9820e04e2973c5fb0e0d1e1e280923c89e3130c24a44ed8bce1e1a25ec4ed00f613c225bc4bd0cc212da972c6090e0d4b8e428886ea5c30ecc1d8802e8dc31b54370871925bf1b5434e86010e0115de2a58576a5bb154c30b83710d66160a375c67d0dd54b6e1098566a5b3154c2ab81f4904f1c7c41385b68dd31ba496bc5b710b621ac41352d5875e0eb401752d3805605e21a0c0990682043c01752d1902e21ba967c5550aae00ba966c69f0dfd1f4641d87d0a59713e42fa86f8a593177421492c7874202841e352c58e3e21a438052c38c4e217442f8834a583177495b8627257f1df44358832a57b17ec37f47ab8aa21a342f885668f0f1b9c42d871f10d21bfa3bfc26b0c511c66956886887f3152c3d587af0e2a1c643bf8815105609342bb83f90b6d1c7638e8786a57715d495cc781102f214440b52b7843e09ac12352b586ca15da959c28305ed4ac61119246a55f11ac24946ff8daa1bfa956c86b10b54aae41d8782a5531e0c41d8870a54f07cc30c81f6a54b0b9402f92a38f4a1c9e4188726a5430ce41ba42c5807e084c0e081de85770aec32d82c4a53f013c10a825503e54a7639d929b90b21d7294cc0d50359040e08281030cdd4a5e24e84a30cdd4a562a985790ba54a4e0e081dc867b014419e83ab06e51046208833d06e54a461d585d2823f040408f528f8202056c08f528d895e12ac337528ba31e188c8c25289864a45aa056c03b01594a1e109804f038207da3e1c255009e08540fc4005801a0014000805f06ce1c8417fc8570f85067e17f819f0eaf1eac42f8756a50b1c7c941c85b0dd14a0605b819aa4ff074c38b527d8db217c434686f4a4f70bbc178807e8e0f1b543508706a4f349e4374885b0e3e1ea441e82f70b66194293cc5a70b56194417b9277908221443d652718daa49c49314717869a1a0405085490ac2202c38b87cf8eea1f3c92985b5079149d603984ee905b1f4c2db871b105949ce43587a8a4e3495c3804463a4b6147222ec45d00ee118a937c42724db0e841e352538bd2494a926c5490d06178c926526b8bea13f2934c2890585499e2a88564a4cb1d1c4248736a4c71b540b4822105f549860e981152111497e17682bea4bb0e6c363525ba4861ff237bc6d90ded496633f85e70dc5495e436925590be1eaa929c0a10479494614082f6a49f1b6437a524d83a61582925c4270a39492639988570fb120a636a8609043e1c042db886d10be20a2923c28305f9491619c83930d120d6a921c86b10d1) (ReplayFast.packedGroup 6 0x186c285870c8dd31b4c11186e8a6ff454c0c99112a6fb08640f1537b8d0e1b229adc375265300ac09952ff820e04ca960c677099a1ae295dc7230f1a09ba95bc4b7096a11d40995289869a157293cc22305f949460cb918ca48f1aa4912c61b0e1947d607280c69457087c415441b8b8e106a435d1bd0ae2489242fd1f50d6e48e242cc33906ed215e2c386b890a31c3c388484f898a1ae2424c68314550fe630583f8833f1b5c0cf48478da649e2422c04b26b51b4600d86d089db1b4c276484384d64b022b2c5510ac920f62a592ba90771a8c97f47178bd21c5a24fc661093d20e636b9250906301149944255809e095232ec21d0cb920be2ff92b690071b544014823864e4a2217dc6d705f515762a4855c822f00d408b45738a9615ca0ebc03703ad075601b81d486a300e41a8434f80720d3a1a9c03906a5029e01980a6814700cc05140a580660292054c033015104c60228130825f0114097412d808a04b208dc035023502e602180b8817b010c05e40bb808602ea0f7c04703dd046601a811890431b5c923436980920da21b5c04906d50d9e024836686db01241b647038daa1c0a2bac54b0ae91f8e42f87e29013217c404472990d61ca2409c86b1025004641880108f7f20c43df476f90621dba398c8310e61201641888228f1720c43c5473990621ce23eec8310fb91f2641887c88f8f212441047bd90921ef23b6c8490ed91d1e42487468e7b212439e47b790921f1a0dfc7b7037d1e663db87988ef71edc3bd47558f6e1d523f6c8050fd91f9e40287e68fa720143e94759900a1d623a9c8050ea520ae41d882a904b20ec41c480b90a2213a3c9c8510f251f9642887e48f83214440547b58f6a1f023fcc7b50ff11f7e3da87de8f971ed43e547fb8ff620923c6c7fb0f191dc63fd87708ed31fec3b447bb90b21eea3a7c8590e9d1c3e42b870e8ca3211c3284765908a1942395c8430ca11ca641e86508b6f20bc2db41bf8eca06fa02fc72b00bd1c8e394805e8e431c8c02f47118e42017a008c71100211c4e38980108f671ecc3db937990ea1bfa17bc6d705ed0be636b82f885fb1b5c17e46e78da61b9a2afc5490abd15862a48560a4ff17a493f528580964a12993c04d264d4cee345933aa687154c9a150018bde40029b3c5ef26cd1bd636c86f4a5df1b6c97752ed8db64bb2953c04f254d4dde07580aca5b7154496d52a180a24a82974c04d25d14b2e36c92caa6eb181c966441180a21042949c21325254a3e01e928e823f00f408f5373811602b20f9c04f03e507d602781f483ef013c0fb41fb809e07ea1bbc05106ed0dee028837a86eb01441ba437380a20dca1bcc05106f11c3636d870c83f3013c0fc41dd807e0772058c03b0161049601e8124824300f409040c580960312064c04b0191160e2a98582826b013409a4139809a04e209bc04d026d031e02580c68183012c06040c38096030a057c03b015d02ce01d80b2824700f40914133809a04ca093c03d024d159e2a885668ad715442b545818aa616022bfc5530afd15f62a9857c83b700fc0ed41e3807e078a0efc03f03bd078601f81e086b301041ac435780820d5a1aec04106b90d6e020835a86bf01041af43098dba0c2292cc6d324b115a62a885688adb15442b646fb8db21bea37cc6d90df11bce36c86f2a58b012c96252838da64a0a84fc6d3213d4dc62f5933ca5b3013c96c5245808249129b6c31702f54d8e26490608e1f1c3c008535b8182024c04a85d2a6b344ac8b08195208d4d46834819522a94cc62e6822d045619bc2398475005d4c968bc92030a36481a962c0e708064a12952c6570cbe1b1a942c09501854a0e36b8d82a32b182405b8707255209328a1c6890d8d436e2f181d3046d427e36a8e4ca0830e8421383fc8acb1a2492e8564a07f44c40c28fdca07b427c0c19134991718243008c8a8da3009c1d993248d9f1b3c32986d0a07713a49984fbf830606247df4fef869a3fba819d12121b60664819500b803600740bc4fefa15e450c0c38feea00318442228636946b0bb415d4031a67e00c24ddc6d32509263e9218806806300c4494c68b05da4cec466c6630d9121762a586050d4a40023ffc8e711ae233c46c854b0c0a1a940f6822326a11e0e3ff885c8063283c01886d300824cf4030801700de28d40f99361119a23d449e89231282177c111828305ee07b435286050f5e0fe441d878312512336030806f002e283c0188a3503e64d843698041267a23342f3898f1222263450e821f24a207b435286050f5e0fe441d89bb0f071e0c308936d048d263e5078031146a23342f3827f0cfe1b4c4c788fd04424d624c7ca0f006228d446680170bce19fc030806f03e61b4c9ad81d326c200fc8ca898e919b00c4466500183da15d27d1c1ed26c521a630487a98da621a238fc71f0f5128d60188a34919b19fc3698041267a233c46c88cd11c9127e32c849f0d9528d649086d300824cf433f895112d623e4466d2510bbe4a12018c0310d160a2499d48b3a572091a018c06100de005c0f9936100824cf435a803100824cf4037801700c207cc9b08317119a1b4c4598911127a239492c86090d424b1442d48b380824cf4037801700c207cc9b08317119a1a8451a89130c1222ca51ac6a10c0222ca515c78f053e0b5436448b38da64b1433d85df0da6)) (q (ReplayFast.packedGroup 6 0xa3e147822b0611548e0ac8120aa43055410b82f2a5230d6c1ab85f32521547e014802502fd54760c48118aa3703ec0c18118aa330ad409155178d2215b2210c47f066e0d3a20dc41b0841545628d9238aa2703cc233523b80e613d2435c86b247554461ed8466aa1f03b4232400f825a003c0f7550d8d521b22a85c5b90b8e0fb23a0c7b50e8154260b084f4a483188c920550780fa01d423255058b0a0d42a81c107264d5406a57812109ee1a2c08154ff8bb24b0aa7ec3850e4953ee34786fa879f0f3c1ee85d2a9f3082401b804502824bd2a7bc02100fd0436086866ea9eb03e408c54f3838a077aa78c53309dd53be10981f2a9db040409054eb81f6061c08c54e9880a12c41b954e7811602ba39ac0830176029498b8734817b020c05e475181fa05cc09787470ea1539604480e101851c0692192730e01538e41587af10e21c02a70c6450c9a537e37f94dda4ae0bda961d2c303d1536e10d81dca9b3065c09f94cb01fa1cdc3a3812ea9af49dc41c54d58d7a212e394884aa9a70a0c42354d1a66e1572a67c0fd0259533606880cf22c5532e04380baa9930374069902aa98f0e347c154c58e461fec2d154c3a7721b929eec67f27b953061118248a97f177c9c7485987262162a5ec80b10dd52ee933835510b152e611192810eae0beaa5bc6a128a552d60f69194a967179c37354b183d62142a57c15d024d52b60b084ef00ee06e2a55c7190dcd52a61488308a94f130c08a94a588d61212a51c0e90165528619391e8a93f038c063549d8e761d12a46c08b02f150ce07080b2846750cca4e8acb062e391c1198df31c2211ac34f830d24fa38cc36a8d290e0613e46d98df3069a1784340854910e221bc99c87e510821584244827d04fe072c0888cd5291a0b0a119d433293a13e46d98df3062e391c36a85071bb6181c1d0823310e21c1c69442339b660c3493e8e33069a1784340854926721f444158561079208cc607549da8660c5c7238acb1c52069c1868d290d425274721870310e61c6c29084cd1be55276343949ba4d6493aa19d4331c89526630486fea92f1e4c15054958d1e0c3c144924f292717041845491822a0a826f3cabf1bce0454664548f84164bd2a46cdb30d1e335493f8c0ea91719cc372548988d650d2a43c67d275152162618520a9071784a2c433f867e11daa40c1150911388697a8e20a8ff1a543814e218fee1362703ce071bce13347104e078992130c703547d8d0e1b1aa3dc107026951e613f82d0a8ef087ca1154759ab6109c6a6547383960d0c2b654718d2a514aa37c073024151b64018d28a8d7185ca34c6b306e215f2a33c1d30d06157aa32c6090e09518e33e86e4a8c31a3c927545f8d2e2102a2ec68f0622493aa2dc1d3053d51661a68560a8af4a3420e4303860619baa2ac1ed26014b8697085d28b6f02dc1d0824d0e3a16daa19cd29062e50cc723545383d2514638c8702a8671a846f9867d0e0621b438a94328fc71f8c4365331a6620c22a27c4e128794fb622183ab0c2e4fb2a26c5f328971a4493353f18d124fc2a24c7e30fd1511e044802ea88b02dc41e54438c0250ac4378706a8830bb4367543f8506502a9ecc68927b150f6356942ea87719fc0f454398c0e1c1aa1bc6a9285d50d609584c50929506e141941aa85f1a2ca17543383d250c62f38c0ea85f0bb4366542d8d6615fa982c6a503da217498282cea857152c35288409457182c51554298cfe1b92a13c2212565509640586bca84702dc3058248a8431ca442d52f7a5ee06b2a0fc283260113c609586a708d613c2a0ec6732725506e13f8ca6a4bf1a2c92f541985060be2a0bc157026d505610b81f8a82701d403c81b8a823057ca07c1b900ea0bca429c71b10a550360398466a81705a417c540985120afaa03c30102f5501639d8720a80701cc27b54018be60d6a9ffc22105f54ff62358480a7f70a2433742998fca202c420848505321af29fcc38f042210f6987843ca7ef1c540f453f5812603229f9c08d01594fc635592daa7df1d4c0c653ed86e210629f5c66f06760d5a9f4c6af0c2a1c329f3c2ed0d914b8e9718494a7cb1b1c2be84c127c70d8424953d786c215f296dc57d0b0216e430c92db27ae07ca9f0c71903d14f7e0e281daa7bb045424481e927b71f9c43253d98d561b1c36484c105de124c1b0857d0b0216e495393d78382159a9eac33906e54f4e9c9842727074e0c43253d183d24c0c17c53cf82d24e3a9cfc4f9273d4f3630a86af0af9081e103878ca79711fc86153c98cfa4e4a9e3c34f0f6a017a9e2c5f10d1a1bca9e1c845083920ee41d86b92783204c42553bf83d21c543f443558be60d5493353a38be24e8a9dec09101814eee07f8132a7731c5442646e987421ba29dbc107276b055409953b38cea161c35d53b182b6048a9d7c1d310914eb604880c88f1b1c8c3c6826ca757161c944c5e12511217e42f9240a753179c0f453a78be2499a9d2c7430e214e8e3469266a743139c367539f8bea1bca9cec09101854e6e29a86cea733110c1d58418a72f1874139c6a90e1909c6139827100fd4e5630e92ec901f12043f3880ea72717940f4538f84464e3a9c8c30d24f94e3e0f4930305f54e3607380c6a71717d492753898c364bb29c3c0f103714e1625084f4a11b133408a81d321194e0e38d851ca703) (ReplayFast.packedGroup 6 0x592607480aeac8f045cb22d29d0359590e07480acac830ce41c98356ac7f0f5c22f563d873613bab1dc0d9077a0292b1cc085014958de1c083668a2b031c18c8514ac6b1e9c3a556338106033405d56318bd618cab17c39706e558b61ce853909e958ae08095f8a9fb0124a7e5629802a007403f5627838a0a4ab12c013003601fab11c10302415886022819325ed587e1ce80f108bd58761f08356854f0a9c0ef551b828a546ab0dc2b3251d023e046808f0ba5563e1ce8157094a13ba109c2132b1d58663af81acac2f0fdc05d56158332090c05c56138332532aaedc0352bb5584601a8149071a576ab07c083077a029aa3dc15728f5100e201840f0ba558361bf833706ce0d3c3dd87c4a71319cc0f44fc38a1a4e2212dc5eb1f85094e129825b0ba5582e07d829d022d582629581b8ac0f055c2528134ac0b011cb01c7230f4e0b82b00c02d03bd57fe08c932f09ad57f6256810b026957ee2099284abf30574090527580ee49d2afbc21b0acd57d620a939cabe706bcaf8d29d023157be1c9841527a957b612b81f5004a0312af5c087017157a62488ed4abcf157c404c80910294b3e04892cea9b3033ca6c55e59dda146c77455e38a363d52af0ceb31e9d577e0678e9caba33ab40a48f0881530ef406c80a8a68f04f407c812c9edb058c1ce84f699cb15442a98ce119ca16346714f6b9ed63db41c38f829e4757449a38f22abbb05340a28eb8abb74bd439f8118abb3038404480c09cff3b8c0c28e7eabaf057427b4f1b81be034474e4cf182a24eea675ccf119d53ace759829d1e35575607380892ba70f6c05755d18416081478a4f6b871e0e2c7b555cf9d66060c77155cd81aa037474155cb87c20d72ae4ce7f03123aca753c2b51d4d571ead68120ab8b3e0c28d8f8c9e8b02240624f279e4e3d141008f329e4f083c1028f26ab370e5cacd4f8b9f02146c7c555c39d72146c75b55c19f3e2b9e2a8855315cd56fe0ac812685f30be4adec18b2b771d4c3d855b9825e4ccc26b55a582020492573cae72b4a56de2c6859315ad33c62c28cf0ab6b033497a457b82a215eaad9c733017156c63ad874302593a9e2a885571d4d3956ad88e4f0b263952ad8c5870b1a3942ad7d2730f1d56b601180ae9e07156c78155ab827e04ba766c049008a3b3295dc0db257556a60118122ab4f197c33585530aaa12ec25c840506e93e467cf8f910d6e3d6aad2c5510aa62b7c2c38ad8ab47154c2ab81f6ab433dcc23f8f90ab3f1034a72559d8aa215541ad559b8aa61554250837691174c5c05148859112222c03f48839106221403f55999f223e1c28d8f10ab2f0f541acc39906b156561658ec695cf15442a98adb95b62b9c2c28ae0ab1b056c0935521873203b41eb8466aa2321b492a82f89d0f3a1c0c48ebaa48b03b4a88505b81da117a753c21b03bd0e8e341855b053d0d162f0834507460f22512c0f308c927ae34686fa93b717ec4e9c6950dfd0556022815520391c9e39384d6928f0a7449fc123201115ee07f81228af30e5c279456386720d6a0aac04920ba27ac0aa42b78f7e1fda0aac15500f604da0aac57b20c241a409c81550092417401580ff06ee40242bc85630d220d6c82d847f13b6274c35b855b20a20adc821456382aa011c823952120a21adc4ed894708fe0a7482d90430ac60d6a2bcc04920ba011c82385790ca61a2c92286892b1a416c821847f0ab6274a2bdc04920ba011c823906902aa055c1cb813509e603fc34592450d8a1a24804905b20a20b14821829d0ab624fa0aac047208e012482e8ea71d4a05540ab84a7072e04d4015952b0af60dda0aac155009241744f5c4b120cd05560239047009241740aa857b1d4a3a9ca95813882ab418402390470092417442c905b02aa4a1c821856b20d2156c4e989eb098a28920aad59502aa1b3aacac13500521b3cac9c21703ed564607f81510269563e0e081da986b19fc33d8c34ab1b0b142bf558ba24e3f440c39088aa8319d4aa051cb9fce468411a91ca98e303ac07983ea977b2ef463881d3185954de26686952a6e1482ac4c0e32779561e317862d0ba55096a12886eab0b18e419886cea8c317b41879460ab074f8437f5581ab021b3c27484eb0c774c3431cc63b0b7218e2ac0c45b0a5a1164abfd27b0d9d55f62f784530c6155ee34386f4aaf307a49dc86b8907717f42a5858d107555de0aa8136aaeb204c42d532b8e4a4caaab9c3a107f555c62c986b8a79748749e59238aadf21bc40586b8aadb54fc2af556baa7e1ae2ab4c6b9278215ca3c8c7911099559e37f85b105ed55963c9880b10820a8423d86bcaac71aecab0c80b106d557e3068630aabb183c976555b8d6e1202aacc50b27d1555e2859246a4bb49741af53b1a7621b2aaaac6430c7a1904338879d0fd60b4424a955385aa1304365555186221bdaaa7c22105ed55362fa945ca5f7110c97d554b8cc60af2aa4c5d90dcd54eea9d8870aa8f0a2493482bd02b60482aa2c8091069550e2c9855f2a7e1aeaaa0c5930ab954fe404884caa7b16142ae553b904a189aa9cc5d903d154de92d86feaa6b1764a1d553388621472a98c45d08ce039c211552f81e214e40dc552d826a54ae08581090cdd54a604480e10159549e23f80f902350fc62dc85c707d50fa61f885bf07d154961f283d30ba51d8e06e87630875))) (q (q (ReplayFast.packedGroup 6 0x16cc32682f6aea311acba8576182d22b42bafc07b08c15d762ad8350aeb70d341e05759822a2532babc34324cd5d561c49672aea71aac2be46e98bca182c37457518d4e211aba7c6b908f25502ba6c04f00a2160a3b7c1ef0ede1d22b89c5f92e25534e34d94d2aacb1a6c13f9564ae9707b441757498bf2163434b8574ae8f03ec08b5745806a00e424457438b1a1a5c35d57418bfa189ab96c54b2e595cfe03995acae7b040c092573b8fce1e5ab9cc4812e6f1f9c3b257358a96180c415484f8cee213a896c67722591f4e3e98796ae670d34aa05173a2e60624850554380460482427c699109d4d562ee81d30b26550c2af864926a9425684a970b1f595cc62148624aa8b5504aa28624ae5f0d0c244572d8d462102b95d2ab048e07942bf47138ed21c4ab94c6150d5e15fab93c4c5090939b630d8e6caacb19dcab254c190661df4a604e6d875639b2b92c169159d5c8e1dc8628ae43009c0158180821b04340c0571f8d664d0ab8ec0a10bd208eab8dc3a107915c668528fe5031245d2b8bc5e910554156880819720a95c560ad94ecadeb07b4b7a57138b1a189a736c443083d39a62c6883c9ccb39b472dce5b0b0e39921f1c5931cd10f461e883e30ba55c4604583eaaa87175caa1570f811e02bab86c729100d5c2e07580b2ade35bc4184570987360d6a97dc5f525f51bee37d8308ae0f17fc31357058d5615fa0ecc1d9005d5bde93396f706ad4b4e01392d2ae07023c9bb570180be1f7c21d53f18d124fc42b3856b07260ce42f98356a2cf2bb4561912d8d32131435e5097a2ce425c0c1912cadff0574091436f80a20dbc0175235898a48d2b7ec0ed26e5204e4098832a78717242e685d127855bee0ab8134adf3163472c56f780fa076c2b356f58d2e17e42c6857527821aeab79c5dd047520ee33b883aa92b1a3ca4a96f1adb2536ab77cfeb2282551e04580b0a9b70a24aa3810124d2536c15f55478512551c0ee80790436048415f56eda5561e7aaa5c6532a955bae9d680c901260c22b74c19520ad5b9eabb813702a20afa9cac50927295b961338638adc7177c33d855eadc307a498192b2adbf5b6414748b383da22ccb67553b8bf6175c4ed85932a755b762c3885cadb71a0c2c996a48337182405b819b0dfd5b66012802902f1558eab18626adaf178c34185932d4a54fca334fd181423f42b6ac5932da9579e2eb85852bce5b3ab6ad6a5297a276ab69c21f04d6496486d877b8ef6219a991c45926455b46a1d930310715b3e2c2885ca8170a04a05554f8502553ab52c2d90d361aea2dbc60b0b6d4cc636e9330a7c317649f054f7808253daaf9c1452be54cbe0a4932ea86b1a9ca1a54438daa510a3d9c6a10f650ade1c182b6acf30e44b5253fd8cfa4ff2b0ac6952cf153860439614a97717cca5d45ad8b5a5382a44c6a72911210e2ff8842ac17051cb05561781a6585ab07c0d32c1d57b607295ecaa3b0514a8e4735819a1cd2a97c1592a5d10861c18420aa4f050ca9353b38d2e4eca0dfc54f037d5b361cd84f2ad9710349c6562d82c258b2153c21b054d563e296958eac3b0e6cb0e561f8a72587aaa0c5d72a8154660ad9518ad9317acaaf54e9872a53a205ec0cd017956ce10c81dca99b034ca6654c981be5322418c13d1061095610a8254a5631b5c958478981a209b4ad98788ad630384b58569782b253b20aac04302a9158e1c985629e8b03847a253d5873656722e2c39327a916f62de85c4a5430e4c9505293807e4a4a3d9c7b325650a361469696a7c34f8438352a9a552508aaffc1492bfd5b1e98388670dc95b1635492eead8759042be56c18b4a16aca6f56bf87b618dab5ec0b70c161bfc43892ab0faa09342da840082fb08740be42b782860cdc2488353056e1362b5dc83f0f360b3a15cc15b024e0ae4b11566f86ae59bc1ad56b9871a037c38856b781da02cab5ac39d09e55ace1ca840506f15ac604494e50c3e0302b57c04502861c92a25c1db289607720ddc2050ab606ec0eb56ad8d12159ab55c0e7081a4e72b54c5bf083d5a9e30f841ca9ef114c22d94f706ad5a9610896a3829e1c92b50d65102415a7e0759372a493492421d569da62e59c2b4dc0ed07b6539ab4cc78b0ec1025e04c80970ba55a5e145802ea9df0704a7756958c220eacb49c5ef0ba55a46ad782a0a6230a0c169931105ed4fee36e93faad1f094cb46c0e510890f061d083c0ad171a1c9cf5689a87609fca1044b58cb21984365449f896e1ab424f84b4ad0f0e541ba461d8db61874386865f0ba548ee03b923aad0b17fc12456838a9617e441349eb8be227aa37dc5c10df55a0633f9582acfb0a24185925ea80350041f6419bacfa066ab3fc15325fd54f62eb953cacfb1d64439567b81d24dca41dc6a3098a20eab3cc6732b0559de306857ca9eb04f4a7a5675896204d2b39d2f50fee136a086c10f021959c604180cd014959be2f98566acdb00e41c392f4acd70e5c03f5617810e585ab10c1850066037409f9620acd31b0c3628102accf01249955665872a10241b95663882a5392997c119265e1362b30c7cb00bd597e295817b062e1442b2ed2f52cb71d840d755d381da574ab2cc40d01ce030ab2bc72f014a0edc1ab56558a6a058427b5653852a046ab28c0230159593e98e81b0ac9b061cb1c564b87c202baad8d5b10359) (ReplayFast.packedGroup 6 0x2beabf7c69b0f5a4c1c3c9887518d65eb465b57db8d3610fa635c6770506602a50cc60918d510fe14196c103d210fc50c57cdade20ccab9cd6b902c614fab79c5fb0f654fbe9f787b0ade301d403982f2adaf17bc97856b98a7e5ad42a04c6b8c0e31aab48c6270c4a5ae435c529fa53e0ccab24c4530c7154febec8a6696274bc42f585ef182638dc5898db6a97f09d418e547990da49549f654779c2a5f6c66c53eda84e304a9c7c549069a5ce2935cb7f2fb62c822a7c50727d90a162a782850e51459e13594769ca319dc35a8a7d05b2459a6ead7332a7e5b6a6ddc6772c9130ce0e68d2298330b64a3c4c178cee1524bf841d98bd61a440ec4be98446028413582f70e3e5bca589d42704425f343d74a19ad82560a21fc85b0b6249cc95941cd839a10fc18b8e2e908716340f68842887f0734717831914322c4c2f8945d087e2b12589c677039a38bc18c8ac51af22e2c63d8e2d02d24e3c2f38c0894330734717831914322b1450d843f887e35e250dc311143510fe1418677087e333c16c81152d2220e250dc68f28ba49ac37b4a198cee07347178319158a35e45c58c7b1c5a389c0b494be8fb3044415d46518cee5fda21fc677189e2c4c619828305b20454b48940a874b088c1a2c5df137507365f481cd061a0d142e085ed0be25b5c34782892de10d165f4869b28ba1c0c33b8ac510de1e4c1a2980b199d0d1613f8cce839b2fa46ea8d79039a5174bfd41cd85061b5434d86770baa17c42fa8c172fde509c11087af260e4ce43e8877710ea276c50c8a1b1b76394460c92532e3a15249448599069a0d140e6865107960f2423780df07420e9438787d9087d600e35992daaff719dc6bc8283158a333c16c811505421e3c939940b17155f6e16c912c9bab2fa42f686fd267e0c725f4cbe91c5a19dcc014be9afb60c546ea86772ff62fa471657fb8d36216c921949918f52fa69c993a917d15f6e716869b0cee1b9442d924324e635e4bed95669bab38b46ea83150d3619dc63d94992ff621b26ead80d0642400434d8d792fb62e2c56295111ba960366bc8b8b09fe2b140bd81692275602e16c949090135b7440493aab013099ca3b5807821204e24ddc9bb05ed60163069630b0075f7c71455418cee0d34aa057a5a9121facbd255458b265512c00c793053d5ffe34897f2affb18349eb57278cee5c9ab5dc54b03da5aeabfdc71527523022bfcc07304f5306660c80a115a95b5e7138ccf1c525b5c60454218a92508443c57f785b209fca4857f582be06e2a4bd49710c15fce26297578cee5d5ab7ac2d92de94b6e933964125b55fc6b869732af735ee44ed45ad85b20a0c34a86d72f1a16b4ab25661acc258da60bcc192e9e305abf7cad515a65d3eba789daafdb161c2f1880cafd708843d957e990de1bfabf1c54b2fc55f9e0e5823ca5e7111497957e5a7261c649ba57e38b1a5dd2bf0c58d25624c6442e53f7a7ee2132a5ac21f29695f7e2fd93e0afbb11acb96886eafb735e41418d22afb30884a43956ba6060bdaaa0c5932ad65502b8bc3a12e2d4eae33b93aaa5734ae412657d783da5d22beac5fb25995dd633b846b2ee95f4e2eb826b28ce5db69a990daac9311acbb6408b81165922be8c28105455d5e39487e12ead5f3e0f09260901b074ca33880d0545428e26290a2aa23181ca8855af850208840e982fd2b5e0a8abe6c0a1069a178c3e8877707965c74be5c4252dc942260e99088a5e309d497857c982d2498caddd5bb031d5f1e34c9312af8b0a0434a94deaf87060c85d54df8c12088ca6f4177812e05daa88c1692a221bfa989c67708d613143949312852f164c2eb86950cee0a5a2afc26b2a750a5e438886f2e9e4ce4405855f052e1aeaba7c5930a921a5436a867710e221bc99c880b2e9e2102be0d7332f6e201abdfc5ed0df15ef617e97bba4e6201abdcc86d24aa553abdbc60b0742209ab9dd73b05415ed610892f6af67179cb0ac6092c295ec62f59266af5f21843f2848485bf19dc26882df0d795eb630386fe8aef18042bb48698442179c43457aba7ae2182727c5931c9d4f5e34c84c508d61fac9eb8492abdb0854af657a981c6030abd3c6570aa24a4c15e57a590de200abd1d207241e1adc8f454598bc25162bd0c68d0acd1de63f38778af3f5adcb858636af3b0884b7041d9aede0762bcdc03f007a0b0aa2cc2d5069a19dc3e087e528b24a240e586b70576044424557998c12560ab61c60d2d854cc63599330931f276c4c79732ad875b0c9335797a18248dc23f921aaf1f1b54bc757638dae4954bb1579590b65e4e92189daaf23461c886819322995e363d6978caf1f16b43288841260e5e3643795668b5b16cc2d6578b8bf65852b63d6c710715e2690391fb08fe42aabc3c39b09ed11ce25c84b708e60dd2bc2d189218206247fc5783ab5e502aa5cc16929715e0605b9056860b0c142e95763aec620fabbfc6af26855df6222977b87560faabbcc39906bd4e969d2812e821b025c086436f86de15f2bbbc6150af95dd634c884b109d5dce1cd835eaee31a342f8856ca52f4a5c25e576f808200fc2b641d983b2159a407c677069a203cb99572788d65c9aaadd289069a556aa2fc54b28bd5db62629757aeae1202bb5c79910cd5da604780b0aecf099c31a5751850619f4ba857658cfa1b4c235972caec7)) (q (ReplayFast.packedGroup 6 0x3932737ccf30eea17bc1fc8677053e1a6c35a82830dae517473784bd1f1e20fc42698031ca139be3ba85ef28ba0fe433b829f0d360a0c36b8bfb09f23e54420883f0e521eb4426878f301639446358c3899e70fe414f84c51c2d1dd61fc829f2dea19dc34d82830dae33cc420877510c21b92679ccf3039a133435a83f9097a3e3a3baccf3039a133433b829f0d360a0c36b8841107e1ca43ba884d0fc21af424082d9068654cc7378cf51096398caa885f30d225d5aa99ccf3039a133433b869b0dae0a0c42088012fce5dd414f98112fde54cc34685f12ead54ce6e095331cb9604614186770dae1a6c39487e12fce33cc0e685f530221a346dd5811899a19dc34d829f05061b5cc08884b1c71604614f8e46afcf0fe414f8e16aeaf1334bab57a18d1a17c4bf955519cde2bbc6e68e6319ea176c3488c250ad6088405097e6aa831a3caa84dc98092011424b4cf387f219dc14f869b05061b5cb7a8cf30dbe55046e4850310c23e5442055418cee1a6c14f83f92dea1b5c14194211c2e2b4471c84c50dca1e442f9886119b61a443f28dba99e70a7c6798e4d07f20a7c34d8e171c8e36e456884c52a821e4471c976fb02e336a6ead45d199933ce14f8e4d053e0fe4b7a86770d360a0c36b84f90bea4f146ea8f95107e1ca4426878f1ca231ac66684c519e55bd62358e16a5734ae443c553f8be25dba9aac59326a90f061a683c0a9f717b4a2e8bd104424cfcbd08c390396602ca01c71f24a54ee62f6945d19694ae62c393b89edb01dca014dd5862253ea1e0c42707811f5e2eb8593283255849aa43f98cee0bd46ea83f90c1e5f6c0e684cd06323f0c0bd87d70f225bd47b684ff172a5c948a74f6d85ea05ec2f68a1b18622c8465b80b702d218c49c690268faf0a0c3eb953f159d1f5e5538a5114e202dc0e684cd0d6a17b450d863114ee4e3416c90611eda41421fccdd50cee0bd495c83f90fae13fc0bd83192dea2e540b4914eaf074c0cc0547d7a5720fe40e684cd0f2237543588a1b1f860c6466a8c31164232dc11193c1085602dc3eb8cd287f34ae46ea867705ea142418c92ed27d23f0c2dc85f702f65bd41fc9810adeb1b9442d9273287e602c58843f98cee1a6c36b945d30325bd40b4914f09f25e0c6188cd3196e32bc11192b103da176c1fc56f596222e3cb7a8b20b03333545c89783af0631aa95ccacb1baa4ae40e68a510d623f0c18c8aa714e210ac05b822327821f5c56452b98a120c647e192ed27d229c45538a510bee4ae45644dd5853e2b446ea96a5853e19dcb529803853e17b4a2e8cdb18d61e3c939980b1856321a6eac29f15a219dc6ea96a59c9a1b9442d9273287e2e5a6eacdd5053e2b440e684cd0f22286c66d47918cee1a6c16c8c6b0f221af29aac5fd085618926eac29f1c8e19dc9aa8db92d4a17c471c8dd50b26336c188920ead4b0a7c33b93551b722b44a2e8cdb18d637543cc8e3910aa1a34c0196a4a6ab17d427c945d278a336c71c8c1505b24d52c0bc5f128b9605626688650e364be697c851c8faf182c30a857f2eee07941b0824d07fe1e163eb8784af1b021cbc653b9a7724b02c09c8792aea5b729e0c69b0b1a5f5c9e092c0b02339145ca8e3f1bbe321495cc0b72fae088c0f692b8b01f2eac2c68baca9871a6c16c94c30d79603635e82d919e9602e14193569b9307a49c985d91b916016673938f1969600e2c698031c815fbe33b8593271e3722679ccf319ce212e2a4884b28315f6e284955caf1f0e5423954799bd204ac5bd429fa6162f1c14f9478af1b06643a857178c0e5c5aab9c4272ae55d3e2ef9452a5c3184497055b9828656e2169c047008a0b4ab79ce052dba31d2b6dc5c707dd501634786f6962719d414182d903a6553cc0087ac853f2c4c14f940517f10a7e14f927d05065d3c605940593b621b492a942696275014607829f04422c4c8a08acb2daf05a45c84b138506059c58982fcaae3069c2188522a83319d4ab854058dfa0bd4615831c8e27181ca9b41d78e26075a979d805250d49b69788a7099731124978429f978e0a7ca3c930a97f7114cb6b4bcf814217a49364bc78d362f1a5e4d40502352f1e339843e8b5b17b488d429f86220a7c33c8bbd17950a7e18885ad053e2f245decb13284d0a7e18882830d365e34405879329be16b416c829f03962ef43d58bc717f65b6c5fe4bc7af72074c6ff4bbd839617b461597a117792c4e9838875261516b62d6869b0cee0a0cbc7846b2fb62c4c6098e15044251ac3d986011c7d2ede30892f2962719dcbed8c131bbe088430387b28b5b2c4c0e6869b0cee0a0cbc7846b0b5a537c1888bb718562f1c5e78c2f90da4954a138bca979f276c96f8cc928d638ea5e3c5ad099a1a6c617886d10e6495438d9427179e2f1c61bc42b0a3930be4ed86ff0c0e32e2615c5ed267d2ede5db8c2f04421ecc3008607186e51ac6154b138cee5f6ca0c8b13182639149f6c2212de52c4ea0c86772fb62b3ca0c869b0cee5f6c9f697ef08920a0c58994df19095fbe98388752f5a377aa0cc31128325fbcc05886d13b62b2ac05d2552ff7509c53357efafde1eb4983879310ea31ac4ed8cd4afdf509c2d68bcaa83317b4a0c8321223550662f683110cee0a0ca0c8a67284e1eb43c98a7705b20a7c0e581d32f422b1aa0cc3112fde5064a1397f182d2) (q (ReplayFast.packedGroup 6 0x4b9464153d18d1636029dcc6d50c0e0e84a7152778daa0a0c93b92b2a74f05a4ac1864927a14c662c28ba8a6271a8469552ed8bf61c1272ec68b17264bb43458d81062e3972984c58510794bb69768e5d0d164be618c8c82a5db1a2c9588bc70bbe19c49e78acca5631a2c3478e48833f04ac0cf52898b0a485a940c0f308c149ae3cd933703d1487e07d8f59828a591a72ec68b1c952f1e3488bc70d1638d221fc6a1087d2f1e3488def178e1a4463e8e5d10b6490c7ac917f8d2a526272ec6911cba521c6054bc7978e3d627c2c5d90dd53dc601a803909153d667ac86911c713d6634883171af63cd60b58d249e1f148428e814b01ba580a779c1a717413b5e212976697d717bc5f54bc79cba1a4418a8d7b178e3492737c4a50979398e34b85d90b1a55e272fc5d92e9255d40f44e5d8d1e1a4471b4b19963209ac5804c6d8bfa17fc6364e5b951a39460b58a809c4b16342c28e5e9c1f490c38145658d12183c35485649bcf0a5c4ed4dd58c3610626e6c4191aa30e5c1bb4cf58f1a083410786ba8acb17acb1891430aca18c498486c8830302440c04cf3a0ce065c88947838856176428e878303d120fe13f8685107d33b61a6921e99c717b42f78d50849f08540e3824f03e51db633b85d927ee213a200c7d50801003e3a3876d001d338604180b8999704dc09986ad2a551bce34386f29993476c84c847f23a5331e8bf918708fe421a662c159023d2f260a480fb179132ce01380252ded1f3e05085e90f9d31ae1d5844507cd30960589547045a0c2260bc02300e6048a5d5c4c927a52c8e92c81d330022182532c1cb0f551f4e3e982a0850b17bc1424a1b8f56084c2bf48558cda5e9a425c38b2eb9200606894e08fdf1a04a4145778d3a15da3f4c5ef2ef91e6e34092888f23178ca3347798bda5172153c1c5054d0a6633c82988eeb19fcb444757806e58122d9c5ef0c65167e0a295da8acf161c72e45478bc20f0221ad80b26325f5a1fcc50925d90b6e38e87ee858b069c0b492b10eae4a02142c4530c6d07362f3979c82d707340b5846b07f219dc55d86e510b649cca1f8b7e839b0a140e684cd058a05ac23583f919861e4455d42c5850a073426686b507f212f40b5846b058a3852169c16922990b161889206850b0a140b5846b07f22aec0b5846b0c960fe436b8cc305b231acab287990f5a2154a1f926a850b0fe40b5846b157638543478311273e300c6d280a116fe05a4b77416b8cee534c1fc86b5050a159c16282850a9605ac1fc8f9505a638542628f8f0a4e4fa4676879115c50b4e142816b1f2a152c2a483f90d6a0b4c2628f8f0a4e0c649f48e3105b601e40b1815703f23d6476b82cb1e690b6eb6693a285a70a140b58f9509f2146416285470a96152436d83f90cee1a6c14182f51c1a1a342f8927d1c1e1abc9f4973d0a5614a418f817b1b4a4f3475f8f0f1f0a5d8c7ac8ef32c8200d43cd82db03063dc4b618de7028a10d41c382d326550b1614283f90d6a0b142b3c1cd097a13347c742c5850a152c0b583f91f2a159c2628f8f0a4e4fa41628ae3175605a40958ef328f63b5a2b3ce15058b0c447b1428582d60fe433b869b0d6a0a0c36b883f0e5221343f08775039a12f426692c10d7a120416c884b050a51dc33b883f109a4b0426687e910822004bd085b3058a183c2f692f8858b167c2b3428586861a6c14186d70ef24e8c66282850b0e156c66382c5234d1cd60c4873490970fe43ba81cd099a1ad425e8a1b09fe48da3bac2830cee1b5c34d883f109a299489682d90eea336436b82830d3605ac33b883f0fd25dd4426912d05b2212cbd094891645212e26286770ab24e3c2c385b30ace28b46594775850619dc36b869b0e521f8453284c509020d0c41f884d225a0b5498981112eea05ac3f48c170eea309442586d70d360a0c33b883f0fd250d45d24c258dae0a0c34d816b0cee20fc3f48a652eea1ca43f084c509024c4c088884d225a0b541a18c170b6650d4c074775898a19dc2ac938f0b0e16cc6e28a2d0ee9305e347831128ba1bdc9d382bb057e16e4331828b0e1a07742958a7584320cca532c3f91c2a0fe436b82830cee1a6c4208c170e521e3c3d68a6518d6330a532ca752a9e299260bc69b05061b5c3478311273e49f437a8da51c22305c70642c5858a5dfa516c60f2af9253e347939e909717acbff47798d360a0c36b8ccb05b21af44268f8f107d1dd633b8e5b2fc6212c72b45b38d5e4f8cbbb459f8b1a161c671456799c2212c67442859992212c662416b87f20a7cb7a87750c4219dc14f869b05061b5c67985672842530c372886110b61f944058841285649cc1429745090a120435e86b90b6615341a1838b05b6167c40e87790bd6499c3488a7d129e05aa3bccadd145a05ae08982fd02d61c3a2b3ccf31cde1dd433b829f0d360a0c36b8dd51c4a2bbc6e695330f224e3c2d98cf51cc61a442f5856724ce30940e5834324a61de42404e2599e61dd41fc829f0d6a38942a4854b1f1e3e5425e85331c725b247204e258eea17b4a2e8cf31cde0fe433b829f0d360a0c36b883f0e5221343c78e5118d64ee4a7d98049bab0fe414f8ac31c4a1e442f68dd4aa671dd414f86770d361b5c26282831cde37349c78e630bd620fcbf9884d0d226032737ce6f0eea0a7cb5282832fb229ba737ce6f053e) (ReplayFast.packedGroup 6 0x1a5c95c408d9bd20234360c1bf03ce2f1c43c886326721e6c6dc4635838608ba2dbc16905f902360df81e7178e1a3c3388e4d0bbe31c40f3868f1c9a16dc2e885c90bde06fc3458bc70ce20d0c04686eb08a618d431b408d86960d0c726829510f2218c43088652672202c38d8ab7011a30cc12586c11052285c5098f0e811b17442f7845307ce02341f54c71a9a221e23ecc4ff247916de0f38b9703ce31c432d85b706122b446c28169228116de5e38de90bbe19c4347868b03ce06fc63887d908a617bc43c886310c24ce440596e30aba072c1a18a15243a040415d82d50b6d487680596d902f24b54b8845b7837e079c34586710b6e1aea3ecce4d0dd7092c61985df0dd6218c43093390fca202cb7192c10d82072c32382d50fb212128f5c30b02f531c634581e71a5e2ade0b5830b1b0902362e485ef011a4ddcb5f49e1956e1e6a2dbc69b1a5d149643c8bc6837f1a2c5e3859303ce391c5e3868b0b0e079c720868b03ce14940df8dc51b0906fe29281bf1aca37a40f3868b178e16dca358d071c2d16de6f481bf1aca2f1c329934303ca177c36981e70a920c546438de1172e16dc10f8c148cab0c2c184452583ce37e20dfcbc71bd2177c345858703ce06fc32a8df91c82183437588650e3617bcabe86311866092c21285248c6b31c431a449783ce391a0dfcbc70d16164c0f38e470d16465434d89e1178e37a42ef86d30b36161c2cc81e70a9219c43298a171bf2284c720824b02d64d0c3758d8503ca218c430886706160c5495587e51016321ca7786bd092e0b540a58e17057651ac0888de1090a122c305864f08da11bc2ad8c151456087c1d481bf0e1e1c44067824ca32b079c69749e1a32a278432ac1e70d162f1c2c98e468c6b195c32a8634a36b023c0565195978e1a2c2c381e71c8145ce6a0816b1b25383e6bb816b1a4137a634781e71c99125e369823f08d61a2c34c84c503ce2f1c33886531bd221e4a1088610fca1fac4059727225a506408882d51c1e0c2c15d94ef0b024d0c1b08d410592125a707c1e70d162f1c3298699098a21e4430880b28325ff46c94de983ce1a2c6e2c16b1a5d35966b2868b1b42351c6b5c16b19fd35960f383171b7134568b98fe29a0f1314671c34d27924f6c9fe4c8b8b0e55a2633c315190927764ee8bc695c720a41704ab7a66e4f2250ccd65053e34524fac5932e6120a62cd82092dc51a467078806874f0e9c6c146358ba64fcc1f543a7853e34b2125c4cd1865079e4fa86350d1e079c6c1930b062a2ada0f3c9f50c6a1a3c6c1868b03ce0e9c61989f50d2a1a3c18a8691236a286437f8c85049621c2348c31513ea1a3c64283a7178e1a3c34581e7186627d418a830b105236dc1a6860d0d2a1a4432986090dfe21bca2c857d0ac6487490d91eb0a520c9431c482993ea1a2c34a8bc70d1e322c37f8871103220a46338d072dba3712414c68b0d2a27d43478c8b0dfe21c499c83a7178e4eac71f424b874e1a2c0f38c3310324aac4fa8bc70d1e46d4609821f10525b745ca8ddf1c7e508c306824a905327d44144ab793ea1a3c642887113ea1a2c5e3868f0c12209472285d70b26189c1358c1293c31834abe49dd90c221e24bbc60d2e3e15f40f289768c6b1a2c34a8bc70c6a1a2c14f88298d1e34b231ad45110f10e9e4fa836f8d1e37da125c2670509079e31a83150d164ac412589f50d2a1a3c63a81e702ce0dbc1d3819a86df194c347868b0d2a092c4fa8c7528ca21bc3f5887110322f1c68b96f31ba6185c68b857d28d20d841b741e78d164ac431a824b13ea1a3c63a946510e220645e38d172de60c2c34a85490cb6194c184828f17fe172411685e31052079c1d3c1a7156d0dbe6f49479099212620f3c57d06c2345c63a946510e61c6c4ee89df13c21a54290852309a6132426a8de928d60dbc6e980f7085a5af41d383a903ce52c24fac68b0d2a2f1c338974e84971a2c34a8bc70ce25d3c34592b1049618d434783151512310c0d386092a6d26fe34a89db297a5062125c63504964ac24bbc3612d79092e3458695099a200c437880b178e4b042c3886d0e2a4f0c439871b0d1e14840d38ae30ca61a3c3458671099a1a545e3880310de202ca0c886d0e2a4f0c96088730e36147429081a7062a03743f28f710d7a0b742cd859910e24aac99c97a5052a25dc538824b03ca4d0c574424b816e181cb5e91950496012410f92ba92ef3dc44bb8721087a1cec1a6955b091611bc08b497793ea51ac4df4635a5621a2c34a8bc70d1e194c4bb8803053e21bc436887310161c5438d8d6b099a5e949e192c1283236446ba85871afa18349a1946b0afa07946af83612d7a315c13a851d2496109467186349ad71a2c4bb880310da1c5414f8bc70d1e21e46b54977978e4c2c436871510f225dc3478d1692ef4c2c439871b10da1c544378bc727861a2c5e3880b0d2a4b042cd85990ce2133435e87e50d1e0a547b889771e1d4c2ea3f868aa5631a2c34a8703178e1a3c43687151cba4f0c5ca4e5d90f22dea345d2b1178e39749e8868b10f2216c921930b1a554f469e88315256239745e3887910b6490c34593e2a8cf1a7c56054358e321c129e1c5df0dd5472626194a4a36b2fec22985ef0d22195c32a86112d2a400413c93c30ac65c0c3f45053a392414c12191b4a7ef028460853e39a56))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc2735d0110aa6155c11f81fb1cd63cda8cacecb05963caa808c2f5047e0c72798c1fb1e6d39ae6be81ed18b1323e18f8f64991b15442a98c8d191e16146444c919cd6350c0f68c909ccf3cc47ba4d65a0223c122b3cd650aa2154c72185671ccd456e8ad8391071e3df28add4c71f1944b62a885552b2d3cc67c185711e61404677d85711e193dee7bd8f9e9ed3154c2ab95929e3b3da42ad8f1c9ef73cdc2b88f7a9f9f0accac64f719f3e3dcc2ad8f249bfb4e7c0594dcb9bfa3d02684cd091b46372c0b58d529e771e44bdd954e9e5b03acb1280ac9d5b3ab476dc189030a3aaa762c5c30b7618da760d5a11d813a4e7628e93032e3b6a790cedd1dbe08d473b4eada6ca3ab278ac3812bb53c3e32f86570d9509be10680db04dd129e2a98555094e0dda781cf150ab63cb276bcf031df1383e2a885531c1d398e14e8f209c1f339c2c28cee9bfb3abc23f8f3a9bd33c947a482351d1937267928f5b053a3b026b2c5531aca164c2c28e6a9acb15442a996f91cc135863118f489a8315442ab95b29a23161c7cf4ce3820e4b3a645c29d233d31e67b68c71873a119250bca171c5531b6bac88ac978f087cbe94ae389c251f255bc5c10b9218ca51bc0d5028a06240d64a17986637f24fbc39d264613da2bbd2df25a215da4fad15b1f9e08d48b549e1986638aa4eed189246e146c91749d38b725aa24e6c03d007600fc8488fd30312456a4e1cc331399215e12586bc90a7525c0f448518ce6398a427d23124520fdc83344238c360eac21148478d2e215a414c60713a51ea630a86af2e991da69a8918e83ab0e5c1ce8418839f50a4bb582a28317085c0f9409d822a07544328753031e027404f818b10c21f9443193390cfa17941a6926b0fde4f74245820b0722073c236846f029a21423abc5b504791c3e028966a8dd7045486146e381424fbc9ff46c187b2174a347c681271d093698096ed0499067e141819e8d1747dc852847f2409125630284948c9b0884325c60909a118fe2f395828c7b02dc80842fd85020454add82fc8b330e541bb4575850219fc4dd455d82564c42164c6a3059114962a485df25ae21e228ec85b0dcd0f2e325863f0c8a193442342fb84460bea1e1c3cb0b520f0a268c7a909a2190ca6e44d18dfe18f43d444978d42559a24ad80b03da4d341234493800e53bc0f9821705790d2e881819720ad0d1eb6c81e08593180c95a42878d0a04541514231824a5694a5441d58bca50ea046c007007e00f41604007811a1a2c11881d5000e185432997ab0a4a125a046c68b046207545e3868f0ce20a541648c33011a0a1c71f408d83aa0b24345823118662f1c34785870dd62e540468ace85930b24003868f0ca60d1c1a593811bbd0d2e34581d50d3219c411884c5178e161c35c884d0e2a1b8a1a3d3811bb10b26345823103aa13142358699000e2f1c3388295092e0a1c61981e719c60b243f5880b092650641b093cd1aca28b471d42c993ba125a143c46b0d32131436985df27865084431886110ca4ce43f287eb10161c6c1438f711b921254427912d0b360b2478741d58d162f1c118834b1866125c9e181d502d6218c3e885df09a2001c28e8d6507823f0c1a3451d8d162f1c118834b1866125c9e188611016092c0ea869b283205ac003851d0a9f0c5c6bf451d8bde183cc0a4347862e355a0eac34703aa33e21a3cbc70d1608c41a58c33092e1bac26883471a4e51ac68543478d1608c41a58c33092e2f1c9e183470bbe088c17a88650e36218c41292ab0fa2092c003854726aa359469485ef0c1e0dbca118ed70a39125e3458231000e1a3c24b434b89a20d1c11880070d161a3cbed8509062e4fa42a7834b1a5a05ac6be884317c9153e118868b0a9e05ac5e38347000e0c5c2ef867106de4f3c540454f978e1a2c1a384d1000e142418b93e91afa604c67c44d183aa08c4268868a8a3f414487e819722e113466b7816b1a31125e18b8d8302d634b21d4c16b1a510dbe5a3816b16650d2e69f816b1b210d1e11880070d160c6461e816b062e3132143c34b0b321572118c007063231bc0ea8d6304462f1c1b785df0ce25b8468941e78d320d943018c8a83ab0c5c003c1e7000e37e20dfc5fd13e906f60d3851e800f079c34780071c9902360d3884f10a65212003cbc710f21a2c003869b2329001e2ba86c1178e177c0df867110c64ce42ae834706965b8c01b868b10c2202c427882510b6278436981e70a920a5435c86bb2582092c2688479105250840de808d092e53fc31280df000e075421d82310fb627dc39240078bbe18944148007050e59b43d28ae2846310ec3ab87db0a9e28dc39241d58d7213443698a170c4a037c01b96910e461c3c3b483a903aa08c441347578876270c9874497811a15d4430880b156e1d5a046c08d092d2ade345816b037e213c0f385ff156e31b4a358e0f062a31e2636cd7d062a323255bc5fd18da0c546b04757811a06fc33885750d16218440586b904961b0442781e70eae17f46888d210a9e34f23abc1e71a8115d604681e70aea17e472345758ce21b4c5e3868b10c2202c0df88632672177c34b855d0d7211e4a1084d127660d2c4128819011a079c2ba82c70eae189472347578d161a5c0df8863103215d4430880b0ce22f1c99c93b310525b8c0f382950eae037ca7f8d408dd7) (ReplayFast.packedGroup 6 0x1d7c70f95cb1d19387e6778189036500166488cef029a0b547b9912d008215442aa959d06ba01a403d83e12b9a33ac390805f262e1f7c21d8f751d0634f47318ee903120294b3880051d3a12446718ece9a7b0614b1c4ceb806a00dc0198e7b1ce532467b48ee293e3060c69e4089819633acae680892c9522a67b985510ac633bc7b98f97225a3e0c06e95c5029a456c2a885551ef201244f88e8b006622a4390805f262e1f7cace835d00ee0edc05296710876020475183f3018527c67b98d971f2d129e7b98f970aa2155464884a713e2572c7454d3d81f6576a4f8cf731f2e3244253865f0cae1b346778edd225a456c2a8855506ba158c1db83e11d023a147418e7d00921adc28d80dd13e233c473980351ccd27c674080491d0a197c33584bb1cea12444f89672992315442ab81fd1922084410581dd1e3132460fe85530aae3d5c10181f71e65129e70f8cef1dba3dcc7cb912d22b6129c4548cef01aa00cc7b985510ac6599c7bc48a999de3dcc0c481851d7a324477844a799de3dcc25388a9031206147588c911dc122a67b98f97225a129c70f8cef01aa00cc76e915b1a7a599c7a844a79c3e33bc06a80330cbe195c3668edd1ee63e5c896915b0aa2155472a88a91d7256741ae856300f60edc7bb94ed29fa3bb43978185094d22a667780d500663dcc2a886b7115206142b1912d0aa21554ace835d00f60edc7318e6700923b346788eb49ccf15442a9805f0fbe110471e85851c69398e75b94ed1dd122a635b88a919dd395670f8cef01aa00cc32f86570d9a3b747b98f97225a456c0c48d3d1caa1adc454c8a92655395672a8f769c3f33bc76e8f731f2e44b48ad85512b8a3a7cae18e1f1eaa39542b18f769cab0844677818901aa00cc7b9804929fa1cbc01987210e7615442ab85552b3a0d7403e83b7014a002408b81dd1cc5387e6778f731f2e44b4ae28e9f2b8606247c5851901aa00cc32f86570d9a3b748ad80410cd6154c28d8f530d6e08447778efb1eea0124a7e872100be1cbc39d87f91dfe130c72a959d1d3a01a403e8ce32b4612ec7338e1e9dff170c2e594f509b23b3c246804d19c610742874efb9a7a3dca777ccef03123dcc7cb912d01aa57947778d3d1ee93bbe04280330aa21554a7e872f1d66029274fccef01aa00cc76e8f731f2e44b42a885552b3a0d742b1807b076e53b4af28085030a02943978e9f29fa3ddc28d8f749d3f3bbc10895e2894f0294b3880851d3e129c7764e7b9cf63a9c73e4eef8422082c7a98ea71e3d3aee77781831d752036341880c9df301241c1932a9dc701240238f2e9dbb05340a58f5499d70374aef4ce99f1a57a47bc4ce58aa6339467585cd0b2633a2765c0fd2b713ace1db835c9d3714ac7cd4e978a7234e2748c0e91a2133ae2a98ceb19c939ae18c8512991332247154e619f2238aa72cc5d72a8939562a8855506ba3dfc1db83e12ce23a0a707c3832d4537f623584889b2f15442aa95ca9ac33e447218d439f3e35847c34d3d8aa2158a677ccef1f3534e60788d1182c206e2677cf731e22567403b807b2c123e5a656c0e90371324e0ac938699230404ace807b0241323e0259446991b3f3c9274c898aa2154c72a4c5981da0f6c05944a78096129a2ccc5530aaa166261cc0e30371308e26b824b09b5095e10a825725b130861f98366983b09649de494b81f6252a572c08926ed252e0a2811690ab17ec3008c1c8b9b161c2c28e4283bf17340c981951d2106360c68c8f0cbe195c36485531a7a154469c8d111a8506360ef8321031909562a9855704a91e266108efe8b9b3b1c0cc8e94894f00f42ab855501220404017418d831a129c7cf4567aec22e5a253cc8f0cbe16ec32b933f0d92159a0c6cae5031a324c2a88c890bbe19ec0ef8bc30b9a129c61c45cd95ca2f0c0c68c930aa2322433d93a910c64ce42e185bb0f2218cc64644a786165e7462c4265844226ea0c6c1df062206346478f5a831b077c186818d05b20c74647865f0aa216ec32b86c9267e365c7308c230ace3cea0c6c1df15ca170c2e685530aae195c6568bd118720a0c110832105ee29f459487b102d21d4c253809b2a52063413281a703ee337c03a8dfc894f32b45948a7d02d22f442ab855103c205ec79041df95ca2154647866d0cae129c76581df19e20afa2c4c75b0359077e0ef8cda894f077c6478f4f0cda15442a985570cae011416581411e5607dc0fd82610f864a1c0fe8e9b1e720af47b080d11296339c70785890f19077e6478f4f0aa6155c14a82d703be3cac0fb81fb04c21f0c94380791d363ce4af08f6127763b2c253811f1dc5129e2a8808703321e242c28ba683bf323c7a782d9052a15442ab82cb1d96129c099807902a2077c75944a7852a323c7a7865f0aa2155c32b80ff1d66077c7b0807d0ae23d7425386cd1c953086aca8efa90ab323c33686571e9e308415f885519e24652610c5531842154472c855703c24d246774ae58aa6155c11f81fb1e6e324473585510aa6155c0f68e591e620c04185832319de2b940f08c2103a63c5c77c8edd0486061474b95291cf53cc611f8c8f0b9a19b419983092b123ce41218e9a992339ac11f8c8f0cbe173433685530cae3cc40f6832106123d3c165901119221b2ca818ecaa023154c647865705960b64677940919e23b2a798c5530aae)) (q (ReplayFast.packedGroup 6 0x216c92192e51209256e76b896f1dbe179c4d5895b13525854480495ba4b2216c921803b00821fa4505882912b53b7e2f389ab11ea58544a24ed792de1b7c01885ef12a93a0e74189649d9f17ac7674ed1807a00fc003830b24d13b3e01f80410ad13a0e4d58e83121624d4972886d0e2a49644714eb780824dc49b08a1c9d0719f47418ea70bce5e74350867d13563adc185979911f93ade003803d007e49a44c24ea7800e00f401f88eb053e3a7493488d89d3b0c2c46c4e83a6760a24471867d0bce5e744c24e7184fe3a0a4d5c96513563a9c33e8e710d423a745028e9fa57a1c64a9c4e9d9356010474f93711a823a9c33e896511c65e7474e4941911a045449048a3914604544a04891912204544924c2b869a3b024f9d7eb124126ae18a898512ca3b4474f88e313563adc0dd8c2b143d26ae73894270f5a0a0c3508ea71d3e1b542a48681108211ac76b8a3913e61ab401885ef13560d347678edd800e4f9a76bcc2b14093b4e47681bb11c93b4647193ed1ce13b3e4768949284e5eec9264ec9807e01042f9856c914b250c08a88a49d8f1a1436a86a104fe1ca423e82a29d83496499b924c9d1300f401f8e889d7307949b04eb78082289c9b88a389d6b06140c18fb49d4f39c44b0880310da495445e88dd1ce23a9c931889491cf23a49b088e69d6327444b5816b13193abe35092769d5700ec01f8041233a3f7c11a91c49d4f0c544be4ea3814204547d84ea1927a164c4a14e9f941639c44b2829f1d3b0c544c24e99a4b620a21d1c3a324993a562c68a1c9d1f28142c989fc9cab39541f74e89862228d2741c54926413a060e98fd09cfb42047e58187223d39ee0cc90dc9ceb149c3864e7186322852733c12b2aa9398e1a680a11fb139561d584649c3f3eb483f818520e538660a5909c930301b400a8135007a00ec4a88981116e131409590711f6e43340c3888e9b9726340dd89949b5325ac0dd89749acb1a5c2c692c09a83177c2f388e484cb179c1324d3b8442436a413c549104e1dcc86d4cefaeda1e42674c42925111dae1a6924c8ecf49fc47841bb8d1a54fa053c0d7046a06ec3b587670f6a1cbc425800d014d323e01980432b692af6311838f0f192ac603a80792b5202b23c4d4af000e588a2ccc193027e56c21bdd31d0359095e4f08ab080bb12f491b405b80ba016ca9496b707b60dec194825686f73d0c0688ea080bb095c02d837b064e01721bdc0050686172c2dd83e728663dfc0698ea0813f058429a81b880bb017412b8005068619b42a885570cae027cad982c106f614d419795e11d8232ea1bdc09f04ae13fc2dd8657065e493a04fc05b2a520dea02ec25700b6032c04f965102b219b42a885570cae0174091837b2b660cbc15e409f84ae016c04f805d06620dee78d8e9901a63cfa04fc05b0196594202ec03b0aae1554647405b9d1a035c02d837b00ba135c2cc87891e7a3b2406b8f4109222b9477e80cb1b2e035c0668e99019600141a18eaf1b962ab40c3809f1dbe58341f9939c8f1301741bd84d70b323a340668ae5019600141a185510aa61e2412a83311d8e3a547848f0d1aca3c142488e1904b23b5c9de8ea71d5a2af23c4c05d06f62b943c482550cbe195c36684d70b3235047c885510aa634dc69d8d1f19de33a23c4c25506521e2226bc65f0cd6387c25d405d80ba3a321bdc05b0196344412bcae51e21016e7468ae500b6017429c85331e15017606c8f8680b73a3406c865f0cd6016c25d84b90a0e33ac7c3405b9d1a2b941bd8e5500ba095c02d8ec70a6e3b4a12bcf090a6e3e2202ec0050686172c2dd83ef0a6e3c4202dc51901ae0334572805b00ba00142a885531cc63a5477e8f0504ae0cdc2488d6506d636a470c82ff069a1fc426b4e638a6e3e5a72ace8d01b22b947838f7f0a563e021bdce8d019a03642a985550b320dec74e84151f01387e1ca95a69b2f05640dc4c9182b25822572cae501aa32440678e712b9a0964b658e8895cb033c5728ea499df00141a18f1d0ae23c0a675c5530aaa5a1a572cae51921338e19b83668edf1dbc0964c9181b63d22002cf7327aa0012610c0db036530761c092f4894f0e1497a40898aa2155c79395b31e45001600281fd094e15442ab81dd011122a60728c1c81133da47914005894e3dcc7cb912d22b633bc2a88555000a3df404495cb02b63a14a768eed2c4233c47684089800a3bec7bb808919de3dcc7cb912d1efa03747c685510aaa577475c803529fa1d7c1ae83e11c3e3a12044cf731f2e44b467781a12b3100167b98f97225a33bc0448cef000a129c7b98f97225a456c77d8c91115205342a8855519d600d4390805f262e1cec3e5835d1ee63e5c8968efb19de146c7ba8f8b0a320534020865f0cd60edc1f08e8303123bbc05296710012003474e951d0096338c26184bb1842143a675ccef000a146c2538f731f2e44b48ad8efb1922053416a85510aaa570cae5815b06ba398c6758e83076e1c8498b8d3c800b3dcc2a885551d663dcc7cb912d19de02247cb8f73225a456c25388a91df600146488cef029a0b5472a8d9719d63a34390805f262e1f7c69e8e671d6a5c547724e67a25a399c0ad94ed1de9399e1f98eb71d5611041fb86231d1e3abc072939c9b2f365c7b94e559f2e3dcc896915b094e3bec6488cef029a15442aa80350e4a) (ReplayFast.packedGroup 6 0x20e64e4806d007a010403897db126a13cc4f38115104f131485647b38bda183c3194705803201c4aac86150d5e1b869f4850906e615f22b4c061135e0d344f1455f93ae0d344d3452583a6500caa7447d89f24d9a1cfc28317d10a6e448899e80c30184370847d05361344304855f073e23ac2b4830d0a4915a63438041249e47ec2fa88db069a23721cfc4d105361b842b4864b08fa157c10f81d3073d192e4a1826b11a515a614d847d0dc201ac4d5806f04f6192c8e7830d0ad2248a325c06b053626ac037827b007a00fc8cc9099053a471c18f91ce8abf01ac4d5806f04f606ec01e803b007e287c472893d04d6466484c8fdd053a473c8e3832d114206248b540618dc211f40dd829b09a226ac036806b00de1ad403082f304f6157c186864b143e239449e826b05b2470a325c29b09a219d4325870504d65b54469470580de01b435a82f3007e250c47481d305b2466a325c06b053626ac037827b09a24b94437880b00da1ad417986952a76250c47482d90c950186382847d00c201bc14d830d0f6601ac4d5827b104e36a42c991cc904f0a6c4b747b3853625bc268826b11ad1c1634a86e109a21ecc382826b11b20eec46947b38d2a0a6c26889910776250a382c6e100c21c14a9d8ed28e0b11f40dd80612a76372cbdc893c8dc311f414d84d10c12018401e803f06223b4415d82d50dc21a542af896f1b52235c33a85d70b2609acab1455f85361344030829f132223642af8dca8dc311f47688e8909a2182447589732fd6264a23ec6e108fa0a6c4d5806b007e01bc13d91988dc3018414d8a390dc2134223ec061053628e4268847d0dc309ac476447d80c2134401e8705213223b410f91cf0dc2252414e91c708fa277a370c6e109a11c16035829b135601bc13d4701807e01042b5429b80c200f401d88e305361c04382894911561ecc11a89df022a3ed23d9c70100c222ac036806b007e27348d4960923551c0614d88e3007a00ec3bc8701046a3fac7da830d0f660a7418f8fe08f67134430489f312451c06471877909a2087c01f91a3073e222419189cc873f00fc8d1830d0376134430487b31142223c1cf82810e020eec343869310911ece186803b007e3f4c01e9091002a004c0c3817f22510e7e268888f2f8a229a14dc06105360e7c7678a2688fb00f44558115065642621ddc28129bd0e7e030829b0f662524471803f03a60e7c1909198873f00fc8d1429b8f66238c036803d007e010403881bb073e55ec37a8f63234642ac8fd86710536074c496834d08fe249490392cb09ed0a6e36a893d1446274414e829b0d2a11fc23e94d4873f134430488e3043e1ecc0dd8061061a0e7c49e8dcb2a9e0a043d794df25561a5434e824714463ae450e439f8daa134430488e3043e1ecc186803b007e01042f1839f10d220e40e988271fa60eec8d2483989a2087c3048889124620e4b8e439f9356005c00988e30daa1344304821f0f6617b4186822f0db224d42f1803b007e01040e9882723323c941cf958707d521a6268821f0c1224944bd90db10731c043b947b38ef21c1626888e3043e1b8630480611da225d43d989948c9719d401f8eab232e156c35d456989a21824382886d24aa20e449a452591b2088c3d988d680c31b842b4806113561494bef88f88a4b149432545698ce219f433d8ec913a114963708ed110d214942f9856890d301842ec85fb11ae2374350867d2b0515a64d5806d00d601bc0388569120a23e461a88f51106244413f811503a6073a2b4c0610ad2521c42d924325ca2484b69896a8ad324b4b6989d08a4b26ac292890511ba24b433f85688a4b01844d5806d00d6010403780710cfa54e4430885b0f26490c292856911f223d4441827f0ca204540e7891903a64cf4488456980c254e442d924310c61ddc01f804125ca087c135892121b615a44b545259356149446746e18dc20184446886912aa25ccbca93c890d31b8443497df00c12236370886900c217ec9f0896090d319cc33e89d88dc321a47688901122e19fc03085d9007e54e437097df10b625b44b0924327e24af44b58647069a4f74446490180c2267c485895490d301844d5864b120224149e4885b248621a2325c0610c9625f448589508c9701842ec864a922f0184490892d121719f4bef4885822a5c9a434d2e711f11f06218922e89a326ac485406180c228120ecc5e50a92074c268924d24b2218c3bb81d9105513463e0886124b1018648b85e51d0626ac02080611dae13449b889d9120a1a54bcc44d19356242c26888e510f2216c9218525a5ca235a268c0611d061344496925910b6490c972896a89a3087c30489170daa01b4035806f00e221e429288632672134405083bb249a2212268c87910b6490c97288630eee245c10f85e5047a074c49041d9877608f2030c9ab00c23b444d4891700c23b442f2860903b223944c6821f09a107660308ed112b619ec434887910b6490c972895080c3018400a80130032076276bc67f1259245e48b88e29d4f1834ba9495b9356256c74e8d41119e192e111864a92b700f401f82bb11ae0bb475349179d06256c48b49a9922223f447c867b087d256e00389ab120a267c76489d10cf63b44434897c922f179c74189ab12b61a844d4891712861824b4049a98dbe26a401885ef133d26a64d58edf24b2))) (q (q (ReplayFast.packedGroup 6 0x1864b82821327e100fe2f596ac8077004c02693348063061cb054017800e0c9415d82bf043207140ee40158bde1834228863080270054009827d011a001c18f979a8027259401f8041002621e442d927300c22184405803b05aa01bc4d5801703e619ecc05869b00621aea030c07113562464c058972807f00fc0098879008100fe0dd895100e2264c4d588fd00c22664037801703e6010443188192dba00f6b948d7c807700540388013008219ec2ef81bb00c226ac01e803b007e0aec0fa899911fa25444c98e9d111e07a4431881906420c8c45b96dd1afa1c144c481a713e907d6009804103ea19ec1a2406b8d524f9a020c1bb002a001c01f804100d615ac4c6406b8baa005401f80410dc201aca8b896b30164c1c433847d00e2288a23ed389002501ae035864b11c901ae370806b00e324a400a406d800e1b22035c0130baa26ac00b806f03e61d9c41a806b00da602c983886703d219cc3258a2280db25ac2f5896e80d70054003806100da01ac03780710c4217fc13586270e0228bc511972908f91d9e00992550e2a602c0f4867312e5175600a89ab007e010448895170baa07d44d588f9050655ac37380128dc3004c00a803f00821754a8b8d408c9700fc0208015000e15aa062c77710c61b9a00ac0150189157e2e883ea89a31764b684015802a2814009893509a21764b6883171309004e0098a0e83b3553c0e992731091005600a81bb862e0312018c0611356247c2c397291225005600a8013062500560098061008200549b88031129a2524469893d062e19ec49081cd124500c600980310bde01049b889ab002e01bc0f99361037625d447c88d712d625544b686d3043e18140ec41bb80de26ac00b81f326c201049b8803f002606ec48d88ed144e28cc0f69344837709fc03789ab002e07cc9b0804126e200fc31080610da606ec47888cf11ce239418b81ed0ffe46442ad91b2837701bc4d5801703e601049b8806100da01ac01d803f00e206ec5178eb712220c5c0f6898d1faa464411a8494837700fc9564015807e26ac0368015002e01bc0dd894511d607cc17989731d9e288c0e9813321c506ee036806f03760bcc490806f1356005c0f9806d002a47a48db82cb0266440a122c1d321c506ee037806d03760bcc01e804100e20914bed84f30c960b648f1909b23ca157c23f88948c9700f44b089631282428a2afc01500da04d401e909b21e604544b088bd02562712122c06f00da0bcc03884f723d20b644b0824b240d06ee03088f100c201b4035803f00de01c44bc82f305b2466c0e98ecf145d029e16c91e88027091401e803f002628d40358245002655ec4d5806f04f61b8447a864b0abd004e3708245037600f401f8041234647ec00982bb127a156c9074013848a01048fd803b1fd600fc8d18013135601ac00b806f00e21d9c3bc954d03e609ec233920f236e473c90183bd014d1d9e036806f05e51b86122806d007e01bc14a86e10ece468c14e82f323d11d9e122803d21551b861228687249e1bdc2fa801309f915a625084ee8abf473c122c31104891256111849488fb21a474a43ef8d06516a122c0c5048a1a1c354831f0d91091600981bb00da00fc03884f7048a2284453889f112a222444084cd03a6469a122c01300da01c427b80c5062e1b7c01e803f048a372c4c4897d1326248c84688d8848b09144a2892d02d62482122c01300da01c427b8a0b0026270c01e824513910a6e2c98bc6848b045426690ba83eb26ac1118221119d03160308a14802701840098a14803307b41644013802600642f686f30d0e1aa4b62860f0a52149c98d8636803307d4009968b00c201ac00c8071018a278c4cf89d70d524e0412289b308c227541ba84290b0a2b8c9108365138903160fa80132d1601844d5806b00de0a6c48f89af147a22b4478827b04d6031214dc0130d524e044db807100261aa4122806b2d164e0423081f5008226945028a01069a33a2122d381003201c430a86e083eb06ec4fe40138376004c511806100de01b40358071037628bc18b8eb0802713440098a0a818b00ec0208e62802727240308013115a03143bc847d129a1d9c4d740c580c200f40208a3d0b2603142b490b118da0c448fc40c580c200f4aa684f918da42fa009c9ab00d601bc122894f0ef209ec009855f069a164c46d826b06224732009c06b048a26ac037877904f601c40dd806d0082004c2798e8f07de279a009c9ab00d6004c00b804100de3f0c28480c527d207d443491b923a2090c82c424585360d341228839113509161a685e1076e26ac035803d0076004c00b804100de01c44138fc30a12031423093e903ea21a43cd90b11ede3fc482c92172372201c45288a307720914b4148698b26161c518482780e20d34036803d008213cc4348593114a209c4f74869869a40a21f7c4c524310a6e0dd806d00e221a414d84f311063a84492893109f248d214dc9ab00d600f400986b11f861424062870d07de269c14d899b0b26401c05b88ba87df171c2dc803b008213e41f7488390d200f444189ef112e26842c9811509f242fa441c07100da13cc434803b0032010426288830bea4e7c27c92fb07de194c1b985c70afa01c403684f30cea0054009831702fe26040b5828111c625b44a097ec910700f44d3829b0b2642e2434c47d1349) (ReplayFast.packedGroup 6 0x283401b80350002179c468867f11aa09fc0e740018006000449c867f2876218416489ca800721fc44392590cfe21841648892800300043aa8867287607a433e892a800300cc01a8191034e22c401a8033031e06440d382f50006000402a8057006e19fca1d88610f260a8c152827f05ca1e843a68174818b03144ff43558cfe073a062c06f141a031447042cd8bb252acbea40c5818a16c4110821f11f60c644cb82718d3a13b2062c5e7006600dc062406f86220c3449989f90a9609c444c8983138e01bc4f286d705021a14349889f08d65cda138c6ad00df00dc01c803511c2260c4e382810d0a0a8c3ca879726721f9c926806f04e227ea164c037006a2532138c4c1228508e6340953c80b304ac971870680a71c5c5068a0912a2014c11c8a1313fe00e400286db2aae0c6435480590d121b1c36484c109d21384176941506f209c41668907062e0b22166c035059a26c4481895f06ca07b484942cd8d461b4c2a58039006a19f423584870fc21ca4166895904fe249a166c03506ca42ca02cc3192aae1b4c16689b9121e273c4f4867d08d61a8c1b28059286e1b3c49d82d512d209fcb5d42cd8632243ca27893b062e13444c542c9925e13444bf427182065bfa11cc9ff0a9608e44fd86a90632555c4ff86890d8e1b2427584e909c2505c177941506f209c49b885eb0c1e22943184271937a24544658d291f4627b211cc6d3006600dc01c8a2910fa28ec2f5825b267e0b2447789c1123a26b42f3821f07425edc3b987cd04725f2c1e2405380a609c44da42c98d1259241aa892909d62522138ca0912a227ec4e3825b140627fc34e92bd10de21b43f287150bb219f43e7405392a2014c4fd4059807200d426084e113d211ac9579449090d014e504896126ea014c4af886f0fca2552029c9ff141225841b286010d3a4dd443888190ae621bc3f587d50aee256c3448951006600d4164805300b20fec166899d10f617cc1aa94bb24ce3fcc85983d711c6488c31191d504e2240a166c7eb08d60b34bb240598a32016402b85a3100a1fdc24c812b1195014e50489ff06ca180434e937510e220642b983f312a21464000805300b2015c019862126e217ac99f85a310b220747f987331e8a0ffc05c905c89370b5436742cd859a126a1ffc69d0e060d94300869d0a96014c02c805710e221bc3ea88190fd615cc2d187c7100a1f6c3fb84990256235447b821f016e22f422083fe8933015402c849b093211ac26e496193ca256e27086ad2285255633e8039006a37f24a8c7170ac228323e7c039006a50ec6fe89e5289e24ca38bca09006e00e401a871712a2226447089fb24fa605c1868933138e1f3c4c186850f265f4238bc8e112a2226401b8717138d2546b4589a2929f0a8c9b5823c929b1f943c997450c9e0a8a2b0c5df10f24cdc2b0494b806600e4b8d494985e21b3a2b0c037007219ec2b040c5818a08f2009c01313ed1c3e009870e8acb004c2b2463b802618ea4a2c01325c1250e00993309283004c991428d80260a3249ec0132afd24d6009958084e3004c138434180260d02498c013207524b600993148cbb004c32e492980264c32017c013005d01fe009807e924b1b740bd4923800e0c8c193892311990b260f682c892470c9c19486cf2a5e18e2490d4ef236d2336466925e846b3fac11a91a2876b02641da42c985924b449ba491fa82a1b3a48dc5ab0b6250d40f448dbb02e236a451c04911451e260b08788868b052c1a2459981fa1662292c2210a4924660248e0e8bc31784bad41bf8bae06fa0f3c67503cd245e6198a18922719fc59149118cfa4f3a406c5e310192416333856a87f710a41fd4901844233ba47ec153037123e60a9960891eb19cc72f48bb8d0a22ea08bc13d022d23c61bf8ce291db060c4a548eb819a3382474c5eb17d5239e003940891cb001c9fd42bd800e0af2161c00705850afe00382be91c7056c0ae86ce91bb001ca6d48db862252523bac6d30ee9236604b817891af19e4bf648b38bf222ca469c0072dcd233eace9290917b1b54b8b48bb8502524245bc685292122b634195ae915719fcb6348a78cf25b52452c45929ed045e07c81169147037460e48a1877a192a44fc685294d0bee0b482fa9137443c83181972311225e887819920c522560ca90189123064c887488f8b7216fc20e488d8ca6196425d4889861e27aa441c14d02961af2440d06724a2444a434cf850e325f52424c15d2bae212435684ee90930574a804839882e104c2e942c1800e0b02413c4a5282d0cf619e824b1c56130c5c3433d96e22db42648b78802b17bc75393610aa616f47e3955f002a093c19e95868fff004c93d479ba58a031c061846508be024c30996928f134bac27a4767832604ba1b3c7390f9202ec006836686a70cdc1bf83528e0b00cc06687108e0300cc39287110e5e0bfcb388367076e0cd41ab46e181aa03747fa44cf8092133c26196608c5717f4215858d1aca558431546bb8ce619f46fa464b81aa34f22eac387071e484a2b5c15d0f11122e34c84c928310fee1d085fd07f5120e2ee821f04d608da23ed2732a9d0fbe13f82d907dd114685581891fd50d160c28195253107d61c4834e837700dca47417d828604ba046c43108523562038c6870b0a1b1c3558d7c80df122c320848280c3004c0be86c88083)) (q (ReplayFast.packedGroup 6 0x528c8ac41e383c60bbc3674347868e08e43fb8687249e170493e938b195e36bc5f383a31a8e368454d828f04625f3a1a3c7f70d0e4e2c6578da1295e2a6c08a90aa84731fdc343927d2716551c11c9773068e32bc5e58cd1197629dc1a680a11fc51dfe23192ec868f1a1c37b82392c564e2caa3924f0b7e16e422c83470efe14d429985272402227c54d8a67239622a420f8aa708522b2a3bfc8e10d0e4e2caa387f724fa240c3bf43478fee49f41a349039812389c56281d3068e3f420e2c1c503c1238e140830e83b30a040ec48e18d0e4e2c28c84fd0ded08e611c88e10d0e05ec47183ee91ef1a1ca4d86f691c71bf436385e18d5a144211cc23907de05ea11cc2390d0e238437e93410a2d0f1621485e084731a1c37b88e10a5649f43fb86cf05de078c947938b2a8e493c2dd85b908b21b6428388e302f64b4c1f7835d11ee23ec11c8cbb155e37bc7408da0847308e45288b2116a649fc5c64239878a08e4657926115350f166688ac71c1a349408a812b20dd08e611c8abb24fe330a11cc34d0bf61a7c23592cd10e221bc99c87eb249a08e41e28cd291f708cc5c848f79816299c5f38bf9069a3452470c8e10d0e1fdc367928f2716551c193889f14cd2386343927d0fee1b3c17781e32716551c47048ef862a05ea471c2f11995238619291ca91af328c5e58caf192e30c41cf8cd491ab545491848d18862109c55548cb95aa2a742148aa88fef0bb4343924f0b7649f437b86d911960afc3fb86ce9197198c9bd47f7914a57e42b5815d00521ab40ee87f700fa14d427748a585da552c15d856b285d227e7f390a7031245da449c52b2419220e03b807d04f5023604694751b0d02360468d490856351243fd1312292188c8aa482387de364a3bfc77f10da4954411954f17cd208e3bf8871104609fc5e98cf726721164343830d062a493c93e8d05187616e468087cd100a340a411c77f10e2206422c882317de2f6c186927d17a6302c44186ab10fd220e1f78bd30d0e0c3492785b924fa11645f78c0b10de1e74438881926f60b5416781e50afe21fe5f696cf062a2eea411c8930efe220c43f886f0f3a21c4955889f1afa340c1f786a1062a318c5ab826b043e4decb42882305aa065c168489f8efe220c43f887125564ce44028d47061a49f4680974b062a3182449c77f110621fc6a386ad0efe21bc3ce887126720c3418a927d1b62201444f8d0090ff21bc3ce84591a9a370c1868d0510fe1ab418a8dab16b25154632487fa4fa21fc6df48838efe21bc3ce84590d0e1aac44988831a9a0fbc186924f1a0a16e49bd857f05aa079416748938d561a1c2f892da91071aac3bf88710d0e220c6a583ef061a17ec92785b9062a3184135821f2e55220e355877f10ff490c34393ae859f1a84167477f97ce1dfc43f83ef1126351c14a861711061aacaa7927305021a1c9d78dae912721fc5f3889305022292449c3ef08b2354c6a68d7d06323114135821f112633dc4598d4a914b21fc5f386872a9e49cc4528dc70d524ebc4498dbc914b2f9caa787ad0f3a49cc43f877f1b72229467f48b18b0a3cea452c68706321aa47e193af1126227e6d38b5528aa3182449c6a924fa221e18f937a91071aac50d487f88b221fc35092ed1a0921fe22c92bd1b651dfe6d6845917ce1a1c43f82812a9e1ebc93987770efe36744418d9f06321aa462d93af090629946cd488388b236742fd97eb19f91dfe5f3845910fe220c22c8db31b7210ac2fe831918be1774aa787af104a1dfa43fc87f110e0fbc6a3488788b2220e30392ed0dfe1a84682487f88b236746a292ed07dd21f61418c9687470a0479d954f0f5e1eb436793390f260b541d1487b84465cd242bc2112c411166abd830d0bda4cfc22c831c905f01f403c84ee8df74c1c43a94988ab733ec0f68c5088df156c1c594c488db0c346c24459aaf60c843d9430f994609fc67c42a184be4b142e94227800e0a2418786fa836f06d40db84e90a7218ea0dbc1b7127a1164ac241d784fe1a8436a886f10da1e4c420925505420a8c236846f25660b5c112822703ad2076106932a9023079496e48058b0a1e42247c699102e202ca2f8573091e1ae23fbc1dd05d229d21f7c8db07dd1f6e18684fd2f7d1f3e33b885687df0c5c66d830d24fa0fba3ccc2d90d361af21f7c79907de0c5c60a830d1bf21a1c9c58db924fe2b4210bc21703e51f363558795a5561e542bf4799862e38e210bc2170d911e560f2882e87df0c5c3e68e391c96074c2f18ad10f32391c2f683151bf2321c08a821f1a5e09fc1f788d70f2a39043bb860d26dd1f3618b8c148f8f1bdc37c865b29251e662c9879110221e641f78d2e8f4317d47f596b724051e5e03d940c8ee70ac40ed433b86760d6a3b7c5ed0c1e18c23aac2bd051607ca38bc03301ae4bd2386c0e32be91afe2ed88252e4620aa300c14309b64ccc0be457781ba1af435c888327f113762a886890cdd002e1078abc80130804007873701720024005876e89330574b1e448784320af21ffc6ab07f71a2436443c58d564f92164c30d0622329a152c7e10f1e1a1408a88bb2aa612120e7c30d259506462dc870c82eb17b431b40c5a4ca58ca037c6752ada1afa02bc26b2e0d015605880b3004651ba001c033006e00e401a908f1f560f84845400193fe014c03780c50616) (q (ReplayFast.packedGroup 6 0x238e418949d29e9237e01c93c6910f0584b1e480d8b76172c1f542af800e0abc33748058c3e0c723f1c7e30406084410691ac8fc746c410091c6817306b498f80b88f9b1d041a942e1ac6a0b8202cc69f00b112ee35984ba8f6f3eec70f400984860022152c79f054a064c80d479fa2460a9481a4365a09e0fdc8ea4235846a473a126c1ed06ca09323c7c1ed11e91b0e1448a8c8d070e64233464d8d3e29fa2dac4e1269515fe3429480892f49cc9218283092d10062f3864c86770404a46424d816e182c980824d0f3e16d420042a787361b0c36282a7067619ba1b4c3370f6e1ef4a8283688adb03f41c68ecb04961802292c211006a051ca7e4149829205340a7907c88fb172c2e1841c88db03b41cc963e8747058427743479d3230da164cd2905b2390a152c1951cf5076603c97f883af407c88b8197218d07260e485d28003221c00086a926f5000616481d90bf6075c000886f2599000636a868303ae11ac00087cd120e0454342888700e20c3434387e5090a130436586ab1afa238cb9641d9800211b20ebc001068e01c41868d6e80031a1c0388311110e1a0c3e6890703ae076400082a50d560b242fd845908d608843428b33171e152c75742a58d9652bc15240018d061f3448381d703b2045400080a12f920d1c5bf40018d0e0d1c000939f1b4907661a38c0303ae1f3414086d70d06241c08a8685110e1a1c235869f03b2302c2f883ff181a152c394857f0f1e0e8a0ecc6830f9a1a1448381150dae0a040eb869f03b21a1c000939f17cd07662a4834d0afd075e60a868700024e7c3e689070d060b24443847d03b238e42f883ff05021b5c08a86850a4a3904143854b0d46075a0ecc46b0d0a49fc40281d91b8d11f61a38e1680030d1c0008e17000238bc2b686830f9a241c08a8685239211f43f0456d982a00063e68683120e045434282c900021f8c2b68c088fc75f543f191c88adb000434f868308d61f3434288870d0e15b435583ff1206389a2b6c68705921a0c3e68907000215b42fd97eb1a6515b6110869f08d60a0436b81150d0a152c40287291d5e1e3c69882870be2075e0e5856d068615fa000c00105920d1c9f68d1880031ad4038880d110e0ffc00085590f9a1a0c48381150d0a0b241a388df180a152c5ea81d725cd20361a38c030f9a0a043418907022a0b244438347122a074c40682870b0a1e3c9bd92730d56509c68e491585920d1c9f68d1a900b152414086d70d465c34402490780e20c345468a67068e2aec34187cd0d0a0884568846b120e2b242a58eaf1501241e44386830f9a1a143438ad10d3e11ac35583ff12062b1a3f7c1d321b64d4c3f7490385021b5c48147cd859201c4186831119b6328c2fd87cc9047502c92b92cc8d0701c41868d631bf21a0c16444598d3e49c2164c459059234a2152c1150d0a0a0436b846b0d3e241c15242c9910e0d1c0388311061a1164343941b122a208c5478d69059235cc5f086d50d420454342846b03b235f42a587290f1e1f8414381cb03a6362c2f8972f0ad92456038831108b23354038830d06221164a0d8887068e24744938c07157e388c48a87ad260e1e4c43a828703a6386c1ff92df1c39249e22c8e470d4e11640388887061a0c44a0d891d08d61a14bb1886d03b24b7c71d491d8d0e2ff47049427260e49cc43a92df1c061aac1ff93af1bfd2456a138c06921f1a043428a7a9207152448148e386220c3447149079d7e1ca2481c729275d23861a68ea31815235e09490330326065c81248b18306430a443c31f00e121f628d9148861f238c43e830e90ab039403f4807971635e40b48ac48fef45c48f8851b23dd1f3664b86a1185e1bfa236c46d00e10a4e1d58617083907260e4822f00460a4a3d0cdf30d072fe49f68d128a4b11f43c7447ba186060c8c643a3a8e60a1a1a3c6ad110e01c2148c1a702d256f42db4239834e52e210bd1fb2ef2480a0ecc6ab26f501c6343927d249e11641a3847b100e01c47138e3308622b1c05087a080e311ec10b834704721fdc343924f0b8249f49c5845903b2149414880711afd0a46147830903c2198c14883a3295e4ec20ecc47b042e074c3418687249e16e422c8acb03b22a341f7831514e22a04af392e515921f3443841d9916207643558ac8900f1a1c9a0868708f6085c1a387f7249e170493e938b08b2201c5638e0d1bde38cc050846b0d0a045442a8d7b0dae0a04aa787ad24e65cb415286ab1c61215618a823118fa09ac84a48078d0e11ec10b834704721fdc92785c124fa4e2c2a4868303a621545578abb0fde11ac403933924e6553c5468a8107de09fc35386d50e552156292927f1ac60a3c11881e1074511ee10b834704721fdc343924f0b8216ec93e938b08b21b64605868317f2299c1a6811508f6198c34986a90d5a1aac1848c151806303442a88e30daa5f7437f457f88d65cdc6fe447ba4ba5cf48504071a41e1a1c92785b924fa4e2c0388585295e35f41d186ab252615fa10bc7f7179608e43fb8687249e17042dc927d08b2334466a847b051e0c2418a8c970cc630c410b826b043e22cc2bf8cd288f7235c3fb8ca304420d1c93e8cd119760d34340854904721a1c9c58c97164229dc05081692f923abc89b847b2ee644e246bc7f708b21a1c9c58cdb0632235c53b43a383a64224893958b0306) (ReplayFast.packedGroup 6 0x26944d04a7fa2e2437c16591609493008449849a993e6277a23bc6c505de1ffcb14802108ee26a4b3743afa82e19b42978527075e27cc28594e50de50eb61f485f5278a0fb41d6835a875f505c33680710a5a149c1f4839b0a1614bc1d78319019229ea379c9ff14a119b603886db0c4212f4417927514920e7463884ef0746186c0b1815d14fe0f6ca9083dd0de60c6418b827b066602b4189866d011d29fe524839d09de0574310927518e2103425e83a32b1e000427f8a7b937a235a525c13d028e43f2524c82f063249d4310827b097a00044fd4a3f87565a9a4fdc4ff141d27c64f6887f13e2060c4fd4a3d83b20cca0efc1df1d2528ee5218a4714b61344520492b81b624aa51cc235147d28c619386c89417061c7f549fd83123f024fcd11521e2188c88549638b725b6a4a6c963129927468ec91bb23de442c82f80d1028200224a4c9fd13a206544a449d1a046064c80a49b380021f0627d8a0e80e301c42938a3080e3274425e87c100e214123e0c62124ea282451c89b314161f024d9c50f13a212f4354862124ea282451c86db13aa50cc05789b5004615acb7d89b313f128e629794ac946b0c6413d4a33a0be45240cc910a946327449054897912e453a517c9d5112a1f0652487c114a528a60138d50944f27b443f819312a225fc31191149447060c8544a1f932a48fa50dcfdd1ffa188c7fa49d19436274429384bc9427284c84c4a1d84b247d250dc3210c422744507839d0a5a28663cb84f49427431431190b693a327443548a130a4e3f3c9bd8504942b04fc7fc888b20c5284e4e886a90db6284a507ca0f245d284e7cb856a941f4774311923e93ff25b44ff9027032e43424e8c9a30a4e14b4297850b13a2282ea0b889093a348bc4f989d093470c8427e862124ea2824a568001062e505c4d9910723ae460c4fc90b5228a036c4f189a30b32293c52d9751148d26ce4f989b294130e742334a05a30644848418fcd030e232a500d0271f82222c86849ff832a064c80e41d783ae27fc0ca8193201927fe815819921a526ce4d98891912246224fed0d7205e066488e49fba132188c862497f92fe44c24fbca490bb627da448c891229d27e68a290b50306460a4fbca41148e296cb688a4293eb461485b81832291271e4f7916a91af294444ac9c711ae225481949bd937a46224f9d0c12312060c8a749f190fe27b40c190b693df42640c1913093db4a2c8b542ab85564f7a4f4d3f32a49279e33e81cc936f186c36d8377108a03042df802703aa35444db49e5908a03042df80271b99278e8a28193220d264e4c989890fc659724efca55149e2934525883b14b127260a089c88abf17042af49d996d62d845b197511681275e9ea89ce875f0fa401383af280127568ba8fe5030a44ea4e8ca4b085229224e7c5bb0b960f9a4e6cc9b086232924e4c2cb001124be022892e934b17544d2965c858301f44e4428b85160b024e5c07700e613ca4c6c039006626324e4c07909e5271e46b90ce876326741d889c2938b00b40fb49c3a1de064c89749c198e20faa2cac58f0b2a2e7a4decfbf20ee06147d849b99d5a39e476d8e73030639da4b0c961132926de30d95311ba926d6acd847c936729242188a52936308440a592a292f3530431449658c4226c2468c96512f1043636d810c9197188446588d108562a5a4d8d5b715b526be84b8a41148e295424a8a4486f30e5c1bc4961834e25824d6c1831345025604a80c8935734d42158d0e9353262cb1384dc934f051497b49a587160e1490849a392764a74a8d43e39c4a0f8c72b499f828a27c2382c1db29e61c124b7c96f133d2686910837f242d24be024892e92f325e4835814120f916262c490649327264c09f814b21da188c87d498d931a3f624b7c0db12dd267e4b780df01ae3f224ced151032644421d8c62307610dde20d839706ed26564ca8ba30b1a2e7a4cdc397270926661d5841c932f12842c14901963a2cdc5958af5166a161448049958b264c624c9c13f029643d205dc0870175264606e8045027e59b4b2d43b1a28e064c88443778c36107c20d83b106ed175606e81af0ebe1d8439288a30ba92626022898892c7036c4b1494d929a258a4b2c14512c9253606f894c9117020c0cb929901721d74135888a931b3fc43118fec812f025c017498b838a0784382c5570cdd02f6382873301792626024804721cd2616027821500fd260e8279131033243c24c0d16b209e065c878497fa2d6064c878497d81b2033482f497b829238624b0c9611c5525e60a38145027a43524bac73f0e62593242ac04b10a922868988fdd1142474a171c2cb05c525ce4b99233070a488a4b9c38f070248aa15dc219043a0aea4b7c96f01aa03747ed496f9f8a03648b1495f92be40ac0668fc492db449481b819921bd25ae0cb904c92d3417c0cb910a92cb052c09f906c81c3012c070807e92c75334a64904892c31634727495f81aa033c7d249598bb219cc96149559caa119a4a8d149230a064c885494d81a240ba1c9c051072601fa4a4c197219524ee0a281ac9273164c2c28c1e925f010c809492b81a2035c7d0413181f204c2493d115032e41a22c4c197222102ee05d87330b1119b62ab85bb0cda512c16044a78092129a48ec0ed08cd24562588138920f17bc6354903828a060ca8d81932c89)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b4215dc0f51396014c0ae95c704e509eead6952284e703d4029815d2d6a01c49f48a1b04a227b4b15887f030a564451389de84a303d4029815d2d6a1e220c8c6f70df2194c0c8413585da0cca07ac05300e209cc2e186a90db615aa029d41708320ec4029862100e203d409a83e507a6094407582c104f5014e03880f50762106409a83e507a60944aec83e906420d2c07a81352d3e03d41d8841907ca188409a807107a60944190858f0d6a57649f483db06ee0de449783e1076e03ac1f4859d0a32014c192831711a209ec0fe82bb14764cf423b8595086a27d22cec0f5076210641f28621026a01c41e9825101d620bc13d4477a31e288c89f441981ea5c2c09a43b187d201c41d8859d08ee106407a813507d22874b4f88948b3b10641d880f5026a0fa403886210b3a03ac0388a1d29ce235a20cc3b107d201c420c847701ea01c420c83e90c420ec42cec59d2d6e15022ced2250cbe4fa44658319136d106607a81352d3e1062128c2510c3910661f483b100e2167209ac3e901ea188420c81350f821e7c03886db13025394b5895d9244a097c32f952528651f06038923c88ef11dc22184bc88ef150425e4135883203d403893e90c4204d423b952906ee1e7e1ed879e88ef04d420c83e901ea01c49f4862108ee272c4ef937313e11b464278850884727c4528413588320fa407a807127d204d4507839d08460de420384090da202bc73684bc8847283c1ce807101ea10641f4813527d20c64aec87c10c36108a3e0c07101ea10641f4813526e601c420c83e90b3b4fa44d4442388461b44057458f8d0e493a20cc071248e03d4a7293e906f20fa431083b108ee26040008317083111de1ed896a8833213c4d143b180e2491c07a94e507d20c5c0bd89f307610fa619489b308ee058407a80e9037201c43109247083209cc2e385350d520c9c2dc83e727d21ad402983b706f20c64aec83e888ef528c07a43e9925e13a428c8a130d9225cc52592310d120fa41ad81fd149107e651981f8886b213cb8080dd01a640da20cc39d0a72543a1f4c84f2e02034c06f904e83f32a5c4e84135a47603b42a040f5a82e04d407a807127d20c6425e89cb03f2031c060861b14524e620fcc1f9026a03d425e84f90a6614d403893e9098239b41bc89c083f301c409a831901ea12f41f4841927d215042218379125e5ae409d97390a325e140fc8434889741a488a888b1ff910d64ef85890a3e463421a821112d24caa1f4c1612c5a0fa427944198a82110c9c641f9806a00cc7da4135a82e01c418c80f527d21b6c3108477244a186c32f813503f20394b4680c10b7e009c6a8841903b25ad221ac59d0b1e2b820fcc07108ee4894331813506420c9415f93e901ea0c644ec83170ca618841bb879f2e321bdc0bd8962826b01c49f480f5063211dc4ec83170c42278c3cf88cb089604d49de89f31122296452a8a41148a10d452341358c4203d44f188cb00e211dc3cf93e90632276418b82c12d725ce40fc813b02f627cc0bd892b026a05ec49589af0f8200224f1c07127d203d418c8477244a197c30d86db06ee272c4f249b7a47626da4ecc61b2c5a0ddc07180c1004e0ecc6e6447781ea11dc31089d786320b044e5827a93834fa4427885126da235a23bc07127d20c6407a8621097a272c06389c113ae1e7c23b49d7ad725d7c2a049c181ea26ca2c4c589231526ceb16878993b21e2249cc93918152676150884492bf26748c548cb873a286223bc4771302277a428cb6b16d221445b3488781ae03648ec445188a245e23cfc39d0a66286223bc9d713d911869ae8eb513fa41ea07ac0f505da03d4152c0072a1904d6465879f054a280207ac071248e03d450e8321062e1884139846112be04d4443817b0f6e0ec646b8a5081eb1884038924704e611844af839b110e26cc199816309de0c5c09a93970d521b6c23b845501ea27b49d683b113ae294223bc39b02c611da4d9c317134b0004189496391ae28ea4afc5c70b72258c1f585331349232e4659168925724ac4af49a5a4ea31c209ac6a90db6055c09a802b021604244d248878b8e16e44d99275110e27024d9c5350a72542a4b5c53308b911869b68460919725ac87747c1942a443a230c071248e1884230868713661f0446584e92502140c2a048cb936601c42308687272e491c310845d09f626f418b8a05119627dca0b89e28f8326cc23080710d0e491c9cb87c1282e140c4de854114a24e3444a47c18c4211743e049b3865201c4923961f1366276629a8a0e9347276459744618002118246bc2a522a5118628189a309d613a403882730b86491c354862111ae2aa43db854108c2039c5554aa980e209cc4d184eb0b864e5c92386a90db6527c55448d780e209cc4d184eb09d2170c92386a90db6188419189bd0a82118407388d695571b6c46bd52d11ad2aa6a968a2f112e2942517d14f2182061c7fc49a380e209cc2dc9397248e188493a845d1346493c2829417295a031c51749c3938645a254bd10b23760b2c8f7434b869645e21f4c39b07d1249e493918e93af286c0c48a12930327b449389810c460eba4d2c4dd2e11268616591be92d3033c06a8fa88cdb06247ee4009a2d640dc53f90df00124582038d36d00e10ebe4b4918480e301c4336852d0a4e0ebc38486db13ae15aa2eac5d52cba) (ReplayFast.packedGroup 6 0xbdc1108af0847318444cc409d86421ab42728001013a1b6c18c8fc304e208e497784a5064615aca03863909f6416c9c68a7a8557351c5ef8d7b1856328a11cc3171f860c6400080c51c8a0aac6fd8c731ba22ddc55982391ad109c604e81bd018a37cc138809d062e0aae0628e2906323f0c6948b91055629ac5f08bf5058a2f02155c67d039a35fa138c09d0002031472281bd8c1e16ca04ec0010c3a027428281bd0c725adc7fc8da1155e02845fc41bd84e2027427286ad0c3a1e2415597730002141418585bd0ad6130431c84252d6e06f41e385f7179a33742e58cb08bef045485788e11b590f1e54e8ad314f230ac5344271813a1394356861d0f120aacbb980010a0a16f42b586391bee0004b5b830b19b22b3c08a90af11c236da04ec09d0c3a17bc7e383c70c9e16cc2fb8df104e22fe2327c5ef1f8e40040008bff1c0a374c99f8c7500022deca5a8d16878f1874800878906161ab42de856b09820f1c31c84250da2193c0de8513217a0454667464f837a2b1225fd48710f2302a1e3c61d20021e2418586ad0b7a15ac00083c70da2144c85e811519b10f1e0008ace878709943bf89ba837b4e0ca31409d8d5a18742de856b000213942608789061639340de85050c721094b5b82ab2ee602746008ab91982368c70085e724b202840e988630fa21ddc3ab83c6813b12fc1e18bf117a223cc605809d02ce3fba1e1c67d290e218c43087d10fca1e4c3278ce7196a0d3405083c28c9f3a8c3278dc0897f29bc53e8aa518562b72155c5bd0d1217ac15595f707f506f66fc861d200217bc00087891c9a1ab42de856b09ca2b4431c933f08ae06f401f86890d921ffc00f84be837b109418584e709824e1c9c681bd18362f445fb8b03022a069c7ff80b7178506f633e948710c221943f287930e361f043278cdf037a2ca2327c11503a6121432782868f83394c0de8ba68f131ab476e89a48eff177c60546fba9463fe230ec0c50c3a1bec6f9946310b6490ca36477384fe22da37dc001018a3912336c6a10df6509a30ec0c51c8d172e6158cce8b2f181c2f482212a9e4ee4983864526f10aae01f868926e20aac9f5449d9f3e25847884467800a0d0c7b58f0d1f063a2c77896211da9094e9428252886b10d48c6444ba0c6443c8a794d92311108e4ca842286f70dec9ae4435a18606247fd4423a22a463c3c4915482771a1c27b40c5864204ec42886211a860e7406292450aa2154c2ab8001062207847cf8de912710fa637784fe85270dc4149437b9162454a1b5c33706fe0daa0ebc66d213104eea03862106f60e7406292450f825954aeb8f6d18f213dc0ab83e91256119c1ea83b7027651ac1f984ff2746108c0eb8621089610d44b0861c884726542cb918e87d30e74233840f07b213fc36c899c86f71dcc1bd8e9108461f047b685cb07d1108ea03877e87d34dcc211437b87d2031450d84a3093a1f047b68d1112de0dec27f86ef0605214627f80c48e6b20c41b387488b2f3ff4862873520d10d462cb8350886b0aec21a896c8f9304fc0d647c1818a1b4600084fe86f727b4246877f10fe06144fc813f01fa0dec097466981fa1b420e4c6690391187688a90690332455221ac40d0869031650780c5073a13dc0b0815702ba188463c8fc309821094a0389f30c3a0aec212840d13e6225430e479f820e52323c4d4d920d11dfe5138773894a0fa2062c001018a27ea3b3ce2b18662dc200bc321002d1cb682a91768e0305144bd417f813205fa02bc5dd00ad1b4609f876684f703a413d441f936a107a098c13d026115860ac8cac897f086c3b94475819a1c0204ec5610139101e359897687bb00d45e4400b81be002a1a2c67f10a503167cb80c5094a48f2062c3451f86109435684e709824e1c062840d081212fc23a89052a521b4439640c589ce4e1c1a286ad09ca12340629407112903161f986211f32443c2b590c1018a20c40769521123a0f743a4921b236a1f2420388f1244d1b4697e82728b3b45848758197208d0d16310845d076e1674272950f086a1ab436886db063e0c5c2b583448e5b5e1430e46d18a2648f2181c30302f50d160bd83448c3b294c3bf8a5c8c375bc49b945cb82ba5a821a2c92b229e4624860906323e63fe4b26872d068916761ce859581e21192225c9650896463a2bcce2b122e285a062cff92182418c88780c5106110d60738c70883f172c2e1841e86071b7418144198e861d6c49d4009a2d640dc0688008880303644ba43e9a46249048ef43b3871e16821d8d69903610de65f3826b18bd0dde540829f15190b062ec978a81eb0eac44783e680e32ca45798b27163e1004582405380e24fa4029815d2b2203d4923861b097a272cb5a84f306ee07541d982c101820964507962b0a6a289a160c0f500e2186c923805302ba13cc0ea85bf097a15e49cc839b06fa1464b5a862127d2272c16092250cbe194cac886db06f258ac29a83b1249e0484b878fcf146a00a443f8a1b131a27b44b781f7030a264a1d8c07101ea491c25e837900a6057430d85792732140a1bcc07101ea491c029815d09e60e6c9f492250ca6186c0ea85bf24ce287a15dd37f231909ce9bf918884a346247fc8185229d03d6128862101ea275a128c0f500e24fa41bc805302ba130425e96b5057609cca7682512d7213e46788a2729ca)) (q (ReplayFast.packedGroup 6 0x25a400186db02f61c2c05580b301625adc039802302ea04cc056808f0de227ca056c55103be27c457e8b2516962e847218b131a5102ae4b4817b13e601c418980030bea1c2418c870b12d21b6c62c86ef07a605d405680ab1eda2a947b6814700e654a40bd85d3039208bc0e3866f2bfa12ea056c0ad131a00942a881e1154501c64b4800302f6031403886db24161c2cb7893f30166268ca9240c58db60ccca0994a32c861c2c18c802503e603142fa938b0cae023a062d4132c8600940ed80e927e6528c688952909fe3d7c1e8868a80e303a4bfa400382f6144c00194130ac203a4bfa88fd2946590c9f9802503b601c419185f50db20eac9c58657100a174a038d5290626482c7b38f6520ae4504881936907ca023c0cc861f00e1000e179831f0a260bcc189843d12d205ec00184fd13e5000e4b485110a2605ec4f9831312d254a43778c5907c20a4c1898003094212940628a3f13fe390c71d869715a5000e4e38aab041a27d40aa894d076e1b641f98147038a000c0a441c58426071425d84ad096612c423e866e897727fc3308766887b1f0480096b6829327c40a4843c889712341f984ff08950bce199817b133a056c55882f286e30dc425d4ae184be0c7256dc40b01d92b567218d29175e0a7c5a54ad3975e2c5459283bb169525664ac8d8495834a3c22844b98bda5efc92785350971281666b8df5140a304255ed5a508a12ab68b89135030a3f82555d03d22e12aa6b4d8450954b56647304aa39f3e37246724a9f89fe482a54ec1d9023d06260c48e7c953330441358c828fef146cbe1914c8ccf3b0c77b81831e2519863fb800903f2146c83091db221a0b148de46598cb2199c330866b2e7909263048248952f443c8df91f323ba0b148314a7da1a206147dc4a7ba29a06147fb4969824e04940399650920b490cbd641ab92d206ac48243058dba0c12345d0a523ce322c34544b98ca6196425c47f5986637ea26dc2d91a2505260a484db245a0e2c90a418983123ebc0c29074831306240c18fbc8e031c048c0838922f51c061c6838722f905261c687f4828f1c040a4814692d305344b44147a2da051c0a5908094e73e9c53990308feb0e1c1c7921889b70e241c8921688770e3421d87f509b529e627384e500fd29ce0c490028f3739fc78041c58f3607122b6c51b0ad9292e23283ea89b70e3426d468b8d16414c61649e981d627a2524d141141642aa51dc16309dd28ce0e985e3047926ae4d58d3e94531a741dd4a239976328c0b58c96943f19cc5d549e393c61bfa3ccc6790f31286e2b98e9e908321046bf4a19901615da50bc60909d927b64f68c14942b321c72081ed1a5d284e0e98d24940b38d493f8db494035adcb85863893fb02c460b80b293f701dc05649f7860226f24f6c0a11b7115ce34f857293cb1a9c73847658c1209fca1597e88b4f219433f943b0b4e1d921f6c4530bde0fb2309c6130509278e3508d1893bf34646f2816b1c2527669e28d7a93af1774135821f047527460b58d0a939337d414f8d12938300046fc89599b8a392a420c29f1a511dc6608829f17ad15ce34a86a11a3d15366b58db48a3b45e47f58185228110be678846087c70f8c73241f183e25c121fac46b0dae0a0434294d686c720a438c948a844b0a042a641ef8a961b4c2ec86730b1a1a5ca9c895910c6218440c882510165d242b986252e861ae41008363085e0fd40a7872310561c9c3b88223044a05ac0f744978d420a0c24b96c10a39204e1d083fc8a9b0454be3448f90265c4a163d743058e123a238c54d08e221024dbce2b186637b24dac6630d9526ce3538774935f034c92494ca8f23164c3c849a98c2609d4b1846e9892e216a366c6ab0d121b321e5c3cb0dd1266e0ae899a934b3aec78549a3ab9e3c024ced0ab22f2060c8a04999a07e45aa4cac15d2a85264ea4c925724f1171e98388672a9111ee23d9152817b010c05e42c581a227220eac611058a16fc0ea863a8b7f16fc2e38630919b001c466498d93d202ca4c0c6d10979062e0c5929e92f75524a318b76901b00141a1880c92ef086c0ed497580f601cc232488f911e2c5a43ec87d2249235646a918c8387070cad94445a58a18bc316968e86b31114308963106b125be2e0934e8177065405d496d8cfe5f7a1aec35f06ba01f4b00496b89862b021e7c3cf156925a60a18968879f132455640ed81da0f3a4b4c14f21a924164829165206245b486c89c922b9258e0a5813f21ed24e6288923c879f5adc9f983ce925f124439a492b95462a645398de7153d22c64588e42920b241406d80cf209524168b280d1206123ce33e867b0cfe32f2470d42f0cc6497a3bfc5e70efd18d62e9808f0c6923463399470919711ac347446f841611ba45bc20f25e902ee06780ba916345cc704489197662d4459e816b16f91e263c48aec911f2c34583816b16110f1e3088445078e4002445d1531ff6061c8614853853e2a021d8c3cf0c6d09be13780db0761214635996768f8318440ba47898f122ae23cdc5f324cd1e2654a816b15151d5e073879a8c9f27fc20685128c3b441488a857121d5025ea8f9721020e025a2fbd0c92042065c88c43a79c920e9c72645cb82ba5e1a20ec39d0c71106e34a867910060b64a12409d8002027427f8f96878f5a3c20e42c58096014420d4271a6ae) (ReplayFast.packedGroup 6 0x7ec2dd825d013a163c54f425d84ba197c32b86c9051e4a940fd817b0a1e144418d95d9083d0a3e18f89a2851752bc952425d87a608bea0389b881570f4405589a4845b16ec32b8c8c83f73e6c32f86571f2e149c36341df803a019409041c581d627a4059418d8012000c00386f509fe482c004c3230011016e7b88de91815002602d8009038a0c7c4138f910319016e190805b001207146a185510aa638ec7888f9f0b9a3bcc644405b8012077c6758ecd0aae000c2a881c52a0e0774188805b063e063419e8f90831b15442a9849d1c85016e02d85510aa6001401c8343031a3b647888f9f1e4a3dc409f83e312c211bc1b18de283bf10340e28003061600242a98557063e08b418c81fb02f6077c54b8c59015908b62a885531db23c447cf8ea5032e258456a41c58012170c2dd83210c650026191800883575644230410daa4e1d0421040958c1e17bc07a93f5012903d62098611081a5a3c31b400980123e64001831109fd01c67db90d9030a4332004c003062213fc0e28009045a0434001807106160c4407a87090e1615ac07689dd100e453a07accf12a52144c56d89ff035627742e5899b01e907160868250801308b408680092d2a09440e28512845b000c188932d021a000c038830b062208b4384856b09fe09448a796b713ba201a116ccf10a22144c28082512a52112a0fcc40d08b907264a8838d2f2105d6b5b825080e3000c0ba807103921b6c00483110e16549428041c980e20024001830b062205d40bd85010cce54944028512838f17242e089290c620e64bd8408f94f6461a004c5c90b9e000c00380092a5203b49f98073011e0ab42e781c70e12588a0e3c5d10b92173c28994570a21023e0048003011e0024a9485c90b9e03b49f985c12ed204340ba8f6d07c25c0c4a6800306160a5418f89c715560554106857913ea0dc43fb9087198e1c041ee918682eb04344f9408f8b9217042e7808f0ba20c2c18f83190c6a05d2086d1eb0005002600480030b9217041858311000e1c2408684ff04a105d6145822e8013000c03882ad06220acc185832115c2173c001800702ea4a5c678817b156e27fc00481aa82eb097418e40c7804604e2038c003061601c2001c00303923d92055c0050686551cb7e89ce8007000c05580c7039205d43e381f90cb64e2c0e341f98dba309418485c9045a4fcc4f496432f9907260ba830d0005071ea5180b32e165f320bac4ff2416000c18b8174838b183c2f780ed2e0618da0bac0ab2a52031c289832313e615ec0ba40c7815659ec06341ab875a38aa063c00301560c04b4f97cd26e502b67468f11030a3bd2004c999155a071c0d58008815702b40e480030156504c191832706520a3c0ed823515ea2bcc0538afe8157000c05580ad0392147418b84bb062a0c3418f8321155a266416484ad07ca2c6416c85d911a22ca2056c3eb0156072400180c7282607140ac8d97270e038c0ac8123005215ec18a832703e607e44c180ad0466188c834887f033227e2056c57b0159031e06381c90a39031e1f580ab000607241288233039215ec4ff8003062a0c84063840d144d0fae1f581c914910fae19183ea812b174c41c8094815702ac18b8002858b25bc18440ab858a135c19484230156144a211c3290846482a055c6110155135e0e482c50a3912ee25d869b0d422eca25dcb390d2a2cf2256cb07167a2cec50b8af487cb2c5c5d98aff142e2ec2162c003061a0c8c190842307c9071e53e81c7058a44ac0c28fd688fb17dc23e902d0332435223ec1950326403a211c513200214021f5c1c908c10f960e4825087a757247804099813205e21e8ce871e1507260e480050686197c33585510cae000c36e831713160f4c28983d107ca33141938aa287cb000c0e4800506860f4c18b851307a20c0418a84bb08f90f463f483e483930f4497583d325a6000c36e8317060e144c21184ff27220d6c27e85f507560fac0e486c087a3000c1e883d308460c5425684bb953a1142256c3d108fb2b04199442388460f9221ed39106b5108e36e8317060e5a5428943e58fb614021e9d20b07a30c0400143ad97322e6c1608b9c86e321f48a6433d897a3f0c63c42f387b61172064ce431c0e1fd2063c0c9182e031a164c2c916490a4e7b68d108393102c2ca41c7a04e06147d441c581de365a03ccffd231e06148aa400380060ca4190807902f6267203cc00306420ca403c4175889614420a4c32906421eda0a3c7e9075621641e3407992d2051a001c14900f2000c0bd941108c1052603c831f00f2056ca078003028f05ec28e41338c1e18442894079800601e40998323000601e4038413382f6292203cc07900e6049a056c897152d01e60568079000605ec1918a48818b13f437c40ad80f2000c0384079800605ec6cb825102f6000c6cb8333062601e418c8709018a13f436c8d970af617d40928127295e00ac011807b018202b4b9e868d0dde0d6c4aa83ac815b203426b81df067a02b2062cd9700f20ccc3d98312815b3c2477681851d0901e66cb800302f609440018d97066602b427e85110af619642898313295e0dc424683f302f617d41d58125024e00ac014807b00f2076c3d5835b07d61034327842315a902b62898d9706660c4c40280ab8bda18ca038c17b08c1000e038831f00e20c8c03883132a52))) (q (q (ReplayFast.packedGroup 6 0x2fecaaf81e311e6247c5998b6f16422bec5c68b11171e1a840e98ec103da1d9423c919286ab2e44599890b16dd01062a185b5289e010411985ef12b62fecaaf8355097e218442d8793248616f4a1c87030d3a349a2decdd7196e342c5f9854903a63b1c76043559b9e31bc6f88d13296a2fe2020c4cf10b6490c97392bd28ca4b7c61e8d13192e349c324811506aa01045098bd68b7707b42ce4581800a1acc36e8007062a0c2c14496df09264a342c045799c9a15e41a2815b0a8637e472585bb1c8e54e4431886110321e4c2de85c319b516f67258df912b2001400386dd062a0a241858c871a5e4a34b6f84932fae390435985808b77150c281815b0af2392c6fc85bb19b616f42e5c8610f26170e3288d2e8b7b0d149d48c148b7700142838de1172e2fec64380b71bf2001c60a85e71222361436e828906165b7c0c5928d2dd641144288a148af3056ca2785790bbe256c71c45799bf2336ca1d88610f261b3c16a87731a5d056e281815b0af116c635d8a1a8b1f513471c45798a86427c2bc858f1bee38545ca8e4908d613142d88e4517f6321430480591a5916c6262869f08d6276c4df886f1f1e38dc3f282990be636ec0038cd88b1f145c35d8a1b0b62163c5c88b9317f62becbd98b108b63384c7088bfb18065ecc63b458f976e163a2cacc1128a2521a2c7ce43046637cc0bd8d7f05a7131416945799c9a00142a1851707560d146fc8e17172e392c26286990af2391c2f78bfb182a321ca4385e7122221846c287eb0dba4abc1b083c68af3392ca9c88610fd6522469743458ce619f4705415b800a140c2a1851702b617bc2de90010c22557c4f4814682b70d140ad85791c9a38547228cd9172a360c2fd88228af350bc3498e4d1c8a2e546c185fb24e2304a0adc543213e056c2ba8e4d1bee385466c8d2d0bf611ac34f868504fe1c1ca21886f1c7e1fac4f293d91c6d15d61198bac868b15e4a2083451c8e33547088b911afe208c2d885a50ae915e62a188fb02b60d162ec83450bf6133c42d92432faa278a267d5392a6a19f465d43459bf2336c70b8d2f2dea0454a1d827f136621841a297650a920b5472086cd1c71056e0ad84ce8ac3214c56645578d2a1a84543455596fe2ccc5c78b91058e2e4a23ace4308ea34aa28ac125024e00ac28a4553ae1605222a8c12b03da439228ac07b06ad135e18588e6899f0c2c47044bbae4a360a256c223043e2bda0c4c4c52e4e04440c4449d9082391a160cacd05822b4223acd810dd25522237d7df15010b1e339953910c2202c36985f90b1a0b1c47a44678bf650d4aa4444b8b1a217463344238bf64e9cbef8cf885675644159441f97260b045cb44139b7210a46f043eb8d422e446bf95111bb50f9671d8b911afe4b7c92b943e87bb47d4129c00501ca094a1e9ca1d1291056e0ad86ce867b2ca45be8b3d176a0cf408a827f0bb20d121e8d54910b6490c95e92e70c990dc62fd92e706e21bfa1d6ca1d13fd0dc634f8b3086d32e146948bad16ee5d445a5435996a25d4459e433d96522ecc16c8b3c865f54e433e867315690cb634a946685c72c14587888516190ace230943305650b2632d89b4856350cc15888d6856727fc158c1372e7e04e2156ce5d16e50a3e1ac86388517060c90f425db00e234a056c141015909560a6896283e318640f84043808611d2116c381099d02e606780b8806f00dc23740ad84060b8a055c38b06d100160028f968113112428b404781425f22002cf9b1eca0c8404480050b76195c023924e8113001427f405b881a1452023c05b0012016c2e185bb0c665702002c0050a523e6a002c2ad0b76195c023800504ba493a002c047051616ec002822d01125174ad2408999e2022412a80ad0155001602385bb0cae493c14594070b76195c92789b906420012145c4f92e1602242dd8657063e493a023ce9b008d0976196832f011108be19282bc8157016c2e185bb0c620a2c5738466808f011c7b2400580b600142e185bb0c6e2b9c6a18f8d1d7a11fc5594047808e3f3c190808980b6170c2dd86371ac1011e2818321076e08bc8ad851900b600141a185c30aa216ec31b8d431c863e441478f69011202ac0238a211e063cca055cd4304ba001401c805f0fbe11047c3405ba54a016c05585390562019403181b8856302ac02d8e971e1e016c05580f1254a0e743ff40ab8566016c19880aa85170a2c10882051e510a2e7ab82031e65016e32f86570d920c941588f5f05620ccc164828b07b6016a145c2b301573b146a1828b015600141a185511ee22b62164cf97254a197c32b86c905920e742dd85c30c6614cc48e805b8516016a164cd430b8616ec31b80ab05910ac61588f96859300142a88ab315b20d34550409d89c20272158c2b10567197c32b86c880b700141a1855100b50ac615885530aaa4a9404e8d51051e02ac00283430aa23da47bd8f7115ad0ac695282ad8a4e3e6a147c65f0cd619942a8865704360ac4382428b800a0d0c2dd85570436512a12ecae51e0e037c77e415b82b60bb4093422fabba57420fdc23314ad02ae055865f0cae28c2055d2a5015607ec14581fb04ba31647af41fb81564a940ae825d073a07ec04e84ee8157097405583d313465a6c7af40ab815608bc62c825c851758ac3cd425d84ba197c32b86c905da0a2a12ecf9b254a) (ReplayFast.packedGroup 6 0x379c63042b398d206fc63e42979c8636d498985fb0dfe38d443887d11bba0f146fa4147a72213e41f788db000215cc0a382b30796182437f886f0fca0b8c6618de5052e38321e5c147056618242b983db0dfe21bc3ce87eb19fe0f2c5a943db8ae60f6c6948d13131e34921edc6090dfe21bc3f2879d0fd60b8c1e58b6f131e2e321e5c12b2912306465d42e38466158a159c6090ae61bfc4378d2b1c261b5471a8cd71bea11ac4f241478ae6320c0ad814718ed056e1198b14828f4af443787e50f3a0b8c61e97a502563064616403b808211e40ad83cb016600ec0208529085e051c294831927d22b341ed8a70828f14a49f495570566140c22a844f0ffe051c24f442f86324fa42178443271a235c52d8a55148a295c52c878f1481110e9f48fc30576296c52a8a4514ae293c1638a58885f555ca1b938d11ae296c52b8a471482134452143db95922b2c540878f159d051e1ba814700564ed21e5c15b02f50ed696983b482b70c5c01d40b38166056c020803b0a520c649c6831702f62e5446b8cf10a060f6c23042b3aaee1b3a059c15b008214a401d8319271a15ac159845b2fb60c5c22980b3085e2e4c3398b6516a62d1c1e58b10885f05ec0d588d6856714a418c938d0a06113c1ed93e9062e05ec15986b1085e11ca159d3e90356235c2aa415b808214a401d955708924fa418c831702b638fc7228e491a5a360c5ca8c852e4a5f820adc03b008214a418b817b1f86555c221844927d20acc2aa403b80762b3c01d80410a0614a4221845507b62e548c68ffb030a056a2b5c0410ad6140a267d3bd110100ee020803b08f3114c281442388c23f3c28e4263a71a098c150435595862ae45459751152900ee0208503088615ac01d8acb15a22a9c566832f0d2a241442d403b808214a4281856b07aa00ec21186bb06a9108e7238cdb1c9637e42e584ce8077113c22a84430d7610942ba86e510b6490c35d803b0846127201dc03b062a11e49c688808aeb391c6f08e4b0bb217f4a9c8863104a18942c9858e8ad71154227893c8ac72ddc5c28e43110a2c92159c2b30575157e180833281eb37ac7118b891a4235dc7c29303287d001600280f4838b00140e24305800a0c12222c00508890abe00282ae81db00140764177800a05da04bc005012d0ec600283b08607001418142a1800a0a82153c005054d12fe00288a4893700143ab4475800a2122237c0050ad5112e00297028807001466543c7800a251215cc00505710eae00288e4874f001420142f9800a59a2169c0052b0d0b3e002952a859300144224103800a040a143c00525190a1600288d8849b00142e941e3800a19ba0add153231a10d49ce8cf119e500ee67884d705d200ea0a3d3a126b5025617482eb128101062818041159e2abc04a8acf0a86142455d8317151a5d445404095812a2abc5468ad10cfa10fc54040958a862b44557867d012a2a9c28b8607028e2b34414886d0e2a4ea45334147a87a29dc5408aaf0cfa5f7c383827f03f621bc2f78bfb2abe1e7453881e3159102562a186dd15a22abc33e809508de2b2a04ac507000a17bc28b809507565a543089001078e5b244f485630abd025600285ef0a2e051c30889e92001010614380410a06150c04a8b950976142470a850b1bbe360c5ca8319190a0b2469640958a860b3c0ad817b0a120e9c104809519f20b4c695420986de2e4a04ac0050a12142c36d812b2ea20be46c08d570c1e2fec1428095098a09340e280b704110e9e4ef8d6e85f319f4ba88d811afe52242ec93be849b31dcba88c4c82b70b3c2a185090a164a0ca1b831905f209345998cf91a52056c61e424d849a2d1cba88b7e85f300140bd86db0c1e0a1418981c50a3909361268e1118ee056c6b7424d861e11ac35397511afe328c6ab8c4d0bb2169c12689b30fda35f42a493d91af50b3e2a18b6f1ac605a42858dcf0a1237946b18b6f063231bc68982c9816e088c0cf4287862e0102104d01719e229ca0adc5d9122101060208b95041201041d385790a0601040ad82092696377c2a18e490d2a5eb4437879310e220649558d2d059e2fec1648c850c1a0a1c71f42cf8aea39246fb86771a5a112c71f85812fee3362164cbfb190a0a14c048c12850f52d4609420982b61ab435a80410af2123428c944f0b6a37dc5068a11172a33646ef81150d0a0b2425d8d830502502c17c95110f5a068c0d286470fca1e4c2bf848511760a1c10497548593377c3038cd91bee1b74696870710de1e4c609827f0ee60a1c16a81d3096a0b2426e8e3683c707b424d82ce808301042bc81e308ea2e4c1b18b64893b2e4c1b78b6e88f32e4c4ed8b9088eb4d2c0ad43eb893a390a0f1c0410af2056c28181e30a850d56372885b2486200c1aa8d2883c7141c1f58bfb0a0e1aec0f1847508f245fc48d88d110e2177c95584bf2dca508a25fcdd92d92375a23ccc7f2d9223442ef8c7c88eb4b7c43687150dc90fae35d83eb08ea17642fd9549274e216cbc98d8088eb390c1b18dda8847108c24e847487d708ccbef953910b6490c1aac9db1a55078e6fa8d2b0d421652020c57902b6140c84f944f0b6a01040f183550bde2fecaaf8b21168e2c445148b8e83c7078c5fd831c83c70c3c0f1867d08460fac69444238bb2108a0f1cdf3197625b46894041a89e01041aa85ef12b6)) (q (ReplayFast.packedGroup 6 0x2ecc1a295390eda0cf44308593000e1f945d385f31b75063e454833281eb062401d852700b2505c0bd80f50576082402340f58dbe03d4448805306d1062601d85270a6618e4190920c817f272c18a80be81eb05eca0b82ba817f505c03cc4cf0575016601d84e1282e03d403c84eb09d2149c02c80bf00a637e42ec805309821b4c33e96f503122e2452e86a7031e2ca408a827f090a1f9c2d3418f8bb21b741858315097e2c0c58d81cb03d21dec241418989820624a578ad12dea19f40c78ccd022a5ebca1d418f8d4e04ac66d81151d521dd20c4c6dd061604d425f967d043253b442a88d6817f016407a803b09c2014c69740598076138407a84c1017e242c6f2805916dd02fe689867d2a72216c92180be80b317ecbef864100b103d60c4803b00f20c5c2708d29062a391c6f98e11098211ac6408b910c12016205fd7d51a3101e60c4803b0a4e01e49f484e1031e06ac0c4803b09c2149c03c93e9040e03d4112803b0a4e4fa4270831d03e202fc498422586b22df205fd3e9063a505c35580be840f1384a0b93e90d560c740f88931017e0dc443687152a9102fe30c82bb11025c8413080bf2c5e160a0d5c6df031200ec03c84e106d200ec27094170a4e4fa435584eb09d20c740f88931035605ec46b41ab8c32098407080bf0b0658bc01597212bf20dea03cc18900761384293941700f2014c0bd86df05760da203cc189007613840c780791a520f94723407988ce01e20c7c35507a22a145478abf2ea22aca0c4c03b09d613a4299863a82b734b4724816b1b0504a62f285df1b5d01e66fc8d2f182a279c6c24055a56e0e54b43932908e5011e4e48d62807701e40238a8d155e056c000803a808f00ec03c84f9025200ec023807900aa2dbc10486870d521b1a02ac03b008e01e402a820703120154bed817b0002277c0b486d70ef2063c2628a231dd608920c7ccd7031e30420c4c03b008e01e40bd805509f217b40d582072fb635bc3bc800119460c3c67c8d81022a1a1416c973b0311081ebed8d631bca1de40008cbb1a2637d434d943f02561eb43ce8c18837f044423041ab8c1e5e7a02ac055034b2a34557800102b73944566405589f20154094cd471b4200042a6405580aa01c65b780010411015627c805502f601c40b4817b0252056c0b58a2317ae063e050822105f9056e000816919ae34ac08a943f0f621d4c9fb818e825305a41889817025205ac694815b1a4904a60008e43182234ac1cf92f880e305a468980011bea1a6c0388a2328161eb43ce8c19025204ac6f285090d623f0c25b854327d25e3a038c0011bea37cc188981702b637ba02ac17b1afe358c02a8ca3022a00046c0867719f20c3c16c80711aae2f7c3e992c880e333e40bd850b1f860ac46b781ab025613140384055800236046bf8311302e2f7c6bd80a10b2611dc02a8fe883472cfc596816b16b5056e2c9913e828f000457f4079862e011e01d8047028e01e45468ad109f22a6c2f68779000229dc5668a670b2e1a5455383bb089249b203cc07909f22d4c57d85e901422d1c1108b6f02f61de459081150d0a0a0493f894f171a072cbb88a010a2a118203cc4f9037e17b427c8779000208cc03c815b195e36d414086952a220eec6cc8cb918bd056e0b4815b022a502c3d88753031e02843b8415b82d2188449b8bcb1266335c93180a10bd2088437186950f5e06940d192710fa21ddc2d78609079208ec9298349040d01e600087790bda13e46a38bdf1946360405085e9022a49fc34a8d7b0d1a280403c852925e25b246268d7d0e06087c2a58871117a1ddc0ad8d568467358c65d8bf91b4237d40b482810d2a165c4c98dcf197231ba0dfc5ed1b0a37e42b38c1513da088417e945d19b5051e01d804709f20fbc0a38a9b155e299c0008acd0d2a518453b9391158e1a443b541478076051c023415b8476099c2d6414789f2518418686f50cb6309455e851c811f4b4cb6c96f680f3499c28a8fb2808f00ec27c814702b606fc0bd8001008e01e46da404782f6000411980791b022e4c6fa8169011e0c4466b8c11022a011a047cdf524fa5de471a834d226d01e662c808f08462ab435b8078846700044ac8df882b7051c212800109f2236c1f7939102b608cc14b892b15410a5e1f78001159a2b2c5578ac70bf60d3472c4233861a07ee554899c82b70c34ac68127062a28f20a3c4f90a86051c0ad81bf95a22a6c0008acd15962a3455789db10da263c92a8ac7302e29dcaa78a6682b7000446d83ef272207ec5668aaf14ee379c56341478a86000427c814702f606fc0ad8b531b6a36cc6a38695053e0a5a0adc1bf0a8600041f5823302b61a5414f8b33052f17ec9388bd682b717ec2ed80011726056c7098c110a0e49c41108ddd0c8a4ee2119c0011b02358c4ed887110de4ce43e887e52e6635ec2f8868d1b762f7c6b792c90a0e355a0dfc0011a12000445885430466176c6fc8d850dae159c0df8507182a104c6f082211dce4b1c2fe83a1105908ce0008e4a837f1b5c70b96f5098a203c7758e39044a5dba0adc4591821051e18a939109f2051c28383ef11b6000414b815b037e0acc1198b58856736bc67f88a7195d06fe1f788fb0c12276c43893390faa20940df97331bae2e3421480b7102506fe6e781bf1bdd056e0ad89db10e220941598c5d1852) (q (ReplayFast.packedGroup 6 0x9dc13c86cf14f2505c01e8055184e32946508bc5193e07b4302821f09e20b6c1b84055a1c601540e98bb90aa22f7202ac55b1ae204ac872403d95ee2d241228b1e802b1aa4b62827704f2183c000970500de3a9c3678935253e1c3c53c941702ba009400a80af2a3e13ec3db8895148d005e1bd8321062e0ca401e8055002e35f49f48197014e4fa200bc32106320c5c2b787c3002e016c584401780aa09e401e837b06320ca400b97db012e01e4a0b818e812f0dec1908329014d005e2b787c306420c6418b801718aa016e0f691b6802f005c2b787c3064a0c8418c8317065231340f6860522c246c416c805b043e0dc43c0881710ba1adc8de94170b3a43ac45483ba80b72f745e2812b04ba43aa00bc0550c1e0dec18c83170db63f0caae91f5031a3604538856f0f860c9419481ed23624d64823859d05b202dc6788097193a17ac00b4055807a0c6418b826700b61f0c6be80550169063e01d853e816b47040f68c5518a619cc2c685f929fd015618b805b1afa1f0c194831906420c9401e8055110607640c78fc323ea064441384b125fe02d20c8c3ad124e147c2ce97210ae20b2c1ba9104831f0c5c01e832906320c84192837b00aa016c3e18883014e07646be813709ea29fc12a8191031e22a4aec96cb082a215428e89512f220724370898903fa146c4c3932a831f063c6be4191a3ea063a05ac0b510d5063e2ce81ed18aa314c1638c4a816b4d643b4857103da47b435b8c54814f142405f920a80b70ca418b831906420c9401e805527d21854357806f279a5ca494f8029122a547c4ff4055969a2d2c1338b090bb201546be9729042a53bc3aa80a7163d015624797d6807b0c8418c831704ce00f432986af1afa01545a78b0924fa1bd45a48b4b095a22ca02ac317007a1abc6be86b10e121a4c329832506420c64194805504f21bd45f28d9518ae35d410f81ed0c0a04ac1b887810f3a3064655825d00f1015618b803d0d5e35f43e18709064a0c8418c832900aa016c93e80b50b9a0ebc6c540b592be063c2c4405b84ce365462b8d910b76163405a883c80ab00f4358831903b204da01ec37b06420c6418b832904ce016c127803d244a4fa46be805524fa365462b8b4f1b22357c05b8e6880ab0c5c01e93e91afa4894194831906420dec02d824f19e2099c1cf819107964bfc09b805509820f4c1e28b4d111e2d2c5a193c10ecd0f161e883c5136d0f4e19092cb0aa60aca1e8cc551b1a390c6ae80b726110f1635283c507a2311c9e08d5a87a318ac6bf43c59ace35a43eb8d5480ab00ec02a83c48797055c01d8975078b23544db439f9afa315c5a78d5f07c6511201ec05b073e00f21d7c58d0b0a36321cfc70b19e20c5c36d82b302f60c8490581c5029100f602d8329062e0c64190837b049e33c41cf8a93007a05221cfc1d925fd00f60758d9118ae365444181d917ca2614421803c849f4bbc413824f073e00ec905439f831a2a4a127d2ef0c1e5efc14b808d831a0aca02dc37b06420c6418b832900b635f49f48615011a365412797bf052e0634548424f969a4fa430a806f1c860e7c7e185090796357471583d12a3e10ac12783d2873f390c9f483c51c560f446a78431075e093ea89839527990236194831706320c84192805b1afa0dec1cf8d83168e4fa41278fc30a120f2ca8f83d1011a11741e943d1aa9a000c54643cb83165ca2127c3c527d21854037888327d2143c36d93cd2e5210442028215253e53bc127951f0eaa4a5423e89490bea0b644e68ca6878b1854aac82972596220c0ec84f3250215121cfc329062e0c64190805b1afa4fa430a806f06f60e7c5a7817b13fd0e7e30a93e92f7e0a5c0cbc18d151901be8fa84150af9016e1bd832106320c5c19486a500b6315c5848c5524fa31442c3806f18a6249c45491f51f864e046258053189e1324bc8406fa4fa314430787792f7e0a5c5dc8c270bc631240e982d9049601ba02dc56f0f860c8418b832904ce07b41e28d95169a49f46c6805b073e1de40cb8be326fa32a40e99156873f17341cf41979b1a1de45f1937d1952074c87081972071016e18c8267016a47d4072883d1f864e0491285cd00b61dba1e2c60503da0c94190831706520f145a7927d16925b7440d871d095a0dc21e2c1ed0ade1f0c18c83290b7622a48fa9225082a458430e83bb832644aa1cfc1ed073d0dee18c831706520134025804f0f520dec6be88ff117216ec4a9439f907a457c0cb90e886f70c8418c832904ce0e7c025804d06f60d2c457439f916a0134194832100960d2a1bdc7a90096013424a834b119102ce2958527016508de2f393a90ef608da1b8d35f06650c0e18186a90bc10da618697be844f222446e822686cf014ca1b4359a55250e21aac03b0a790d1614082210b6d0cf63509798852f39d401d41a5834a236c5578a8100022b3400082b3052e2aec53b83ef2722073c13f8a9b098a11ac36a868f158d0cb60b58aae85c7088c35181ed0ab90ace18b81a48563130456589bf158d0a5e1968ac30d322bb211dc0070d5a4f9a119d085200a065483c422581a60fdc1b3420989be138c49442078ce655e20f8c03b0a6602fc27184df0c7506ae0bd91530313159c6c240f58a4e00ea05fc0590076062407a8527062e1b7c28180bf035616c45c841ab8dbe2df47238b8914ba) (ReplayFast.packedGroup 6 0xa3a072d16b03ae2664b0d91ce8177103424d40b78646473a006c00d23b902a610884a6801b03fc00690f1009a130405d803a801b477400691d90a52477a006c0a9001a02dc8ee81df007502a607591dc801b02dc8b580dd23ba04fc05785191e963d1c84c80f901ca3f740eb81af2be61d6c3ae87610e661d0c98b873b0f761f74ad59347022e11ac353827f107e1a14394872b106a1f84084904f009600ec2608481070e0ef44c8963b01521d8c220800d0bba0d44ba04109ace223acb19808307720efc51580a281cb477407280ffa3b603ae29391de81cb426405b916b01ba02bc8ee84c1071a54a401d904f00a247541b2892e818701f40fe8373066a237a05dc52b23bd02de8ef852b23b9022e1eb808a815f02bc0d0897f280e473a057d1df034202dc0578cf1138e52340eb40af816e06840579131276a501c19940af8176030c25891d5091a02dc9da80eb015e065482791db070601247a6811123ba03940d4851b01fe267a072d1db0706477407d8111016a3d34aff80e501ff332406391d881d7471c10891e081cb037401a8ef8818f103429483990935030e09c80b78176476c05a81a10056008c07b80ff020e271c8988195209e02dc0618417081a10548ec91d50a3601240639577026e42648ed8f4d00f601cc060826104be1f8cb0888cf1991031e8ed838d07e603fc84c80f700563d3424684b30a0e57fc1678c33199238ac21d86891d65030e0839131032a413c0d080ff138e4264085810901ee008c01580bb23b601347a680c300ee01cc07391d90a360e3409b848d096657fc8ee8cc900760d6c26e89b68177209c8ef40b781960374061840d23b102d609f814521e202be6789098814f54a482740418bde18442259000807f01344ff402780821512010c027036e592422985bf00420fb4032806700d23cb2013d64908a616fc01083ed0a8a13ac274802700ce3cb2013d64908a600842a284e90b7e0fb42f783e701d624c410c96ad06b6009c9bb40218042114c053402188a617bc318964909d613a431d8277015e008400f81df1e5a0fc41ad803f03b60c8446640af89d213acb2485ef0c6208743628f2d07e218ec1768021003e25dcb3740a7ac92029cb458040814f0cc49cd4087810e03e43ad875d0e661d0c3a6873b2bd620c40b8811729ea1a9c1fa4097a50e07049539752811b187c30c92a080a714ac97592d309fe10f40bd40178a12063a00ac317007a1274046803d002e00541bd8325012e1b3c00084eb00a613a44948b8516ee5d445d64097811a00f400b801506f60c9418c86cf105e49d451a80010506099c2b282a504e21ebc983877710ce0ab404b8ba52fb2302a04bc879160234ec593408d807a0dec1928317012e09e413b808d0939025e01e8017002a0dec18c83170652099c04b850927d2063c270888f092a2ea40b58b74812f0c6444181d91f8600f41908329144a025c000876709ee4c9204bc319007a005400b8283172a09c4983886712f501be82382cb203901861328bbe80b7000c8a9403d86420c6418b832900b63f0c8fa917920ae065401e405b86420c64194917900b622a48a081932206039406380c080b745e4b74914125d20d2a01ec17b2281005e00a832506420c641338017007a30f46958bd7044619cc2f396d1275208dc64b885b039649cc15e827d26ad01561679326807b005c00a837b064a0c6402a803d1a52348c03686ce807b09e413b8565054a00f43bf8c992da230fa02ac01506f60c9418c805500b634a415285650a321aa4977850f176e099c05340558a320dec192832106320ca47e191f5012e34a4367806f09ca289402a80eb0a3a480c82b91e922f24504215814b01750156194831906420c943548fc3062e0dec04b8d290d9e1394273806f23ea099c4c2806107f60154003890113fe209c906409784f209dc046ca790d9d01be18c8fc323ea0c9419083290d9e540c1a58b32802f01bc1bd832106520234696860f002d0236190806f012e023469640a7987a34946898bd7192e33fc11187ee80df01bc04bc0011a5901be694801506f60c8418c8329012e01bc696927d25961b5c61e8d2b1a4a33fc6898d0b044615242eb97c080df3f0c285806e812f348c694801506420c641948267012e16ac2d285a90bae029c7e180af18862cec68789ab016e508c3c283fc815f49f469240a79a520ca418c8321002a025c2eb8053014e49f40578d371a1a310459a8d1b23ea02dc9b140a79a520ca418c8321002a025c2ee8bd8812f34a41338097014e34b4057cfc300a649f469b8b351a3613248c381a70565029e69480a724fa34346208b350c1602dc2158978814f34a46218b3b1a1e26ac11185ff28464afc31440979a5634a461e859304ce17fc31388371066202c3be8b3304ce122c11194231a323f0c6854015862e005467c408d8dea194c04692ee80df014c0c740178dea5efc3298296802b0c941908319062e0ca400b801503b201bcaab91f50d9e138403681371ae62d2c6298d5b025618f2037c88300de47d451280971af24c94901842b16824834413834a812f2d2c62997811ab501be7e1805b1afd01b6270805280b7014c3674055a7d218544cb4015802e1aa41bd832504f209dc01e806d002900f649886ce802b0dec00b856526fa0c5c194831906420c9400a8d7d0f86))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe438a93a8837706ec18b8df8837732ec18a8c6f0c1206ec0008df70cfe2fe42f381d92b0506ee18a8c6f0c1232ec6fa81d71bee06ec5fc41d79bea32ec9c88def03ae37cc4538d1283af4e440eb86f52f7e196c0ed81df800648320edcdef03ae5b7c65d84f903c236845fc8c251d0107663508d1283af0c5463783171bf20c341858df719762fe433f85e7067a344a0e5c0011be907262768df6838f358c6fb8cbb0cfe07345fc41c19bee344c0e0843f0f4219ec4d48dee8383344c14186a129be31ba085c1c90216062e18b8ad08217042c0b9c5330a5a48f2085c10b09c6137c0b9410b89c2042c0e38695155e19dc0e486dd09822b2c0c586bd0d720b542c68ac90d6611bc26b8a770f322a020c5cacf1596213438a832e8217072455784df09c213041f781cf11b64e4448781c106d2062c0858acc831707040e488db27220c3437c96df03c20fbc2708557062a29c452885b90dee194c0e787c72a8e059ca35857d0942062c0d083290336472c530418b831650b20e0c1c927220fbc27184df09c214cc56681730561042e0e08965021507260e38e5b155d071e2708acc83832a8456f835f15b2161c67641bb8cf21a5431f40eb8b92170407382c88037006c07540b5803602d207ac01b01e9063e00d818e80d3006c03441b780360d52059c01b0165005e00d8016835f006c0f84095803602520d4c01b041102fe00d80be8077006c01d4059803601620cbc01b038d064600d8a7882f3006c0db40138036004a0b9c01b0c7505c600d856482af006c4a141178036250203fc01b0681019600d893080c7006c496404d80361972017c01b005d012e00d807e807f144c25b401f83f6482a00ec5fd03dd006e463900b00ca018c00d81b9007d006e08b801f0a56007400d804b009a05e444b401f803600740bc801e828b118c37f414187e61192098c243001904b6135800c803f012c026801f222606648a94117a01600fe025803e821f4e0c373410b8d2a55bc4ed40ffa2de43e40c9913281d7001c14681e281cb5e0c37340e18442171c17b40b7849625aa05ac52b01e902be1f0827a8157052c06d881c800b00144ff40a7860a05da037d101032645da034c6d90bda0f1a033c8d719e208ca02ac0550952505a028c3970a4e15a2027c7cd0231007e00f9051063e415a00fc01f03be4024026901d00a2013c03781310282411c10182e0803f007c033829500d20a54053405180ca00740288295127e014414a801f00ce0a74034c1db20850146026901d00a24174833849120c21234027904700ca01a405580af0f4a02b435a84f50a4e418a057c05120ba417c1c0804f009a01bc43b901d20ce12448309047040605040aa88a325ea40dc2978967085a10e4219895d12e208e44ab40ab809a4074028905d20ce1244830848d00ca01a429684ee814f019400e8946806f146419b80390092082c02f87cb0f6a212c2188427006e58dc35a848d0979021e2068e6b2d95003600680b722d500368e7800d280e44c2006c0e523b606840068f4d02ce021c4cc814513dd021e043810b21e203f402280e523b6058c07f80a7016a02bc00691e101d602ac51d848d025e1d240dd919904360384bc6904e815703fc07291db23c202bc1ce839b083a0e5c8ec91d323aa0034529952914ae413c1b284312c2e02ac39b410b81ca476c7a6817102e5021e07291db010e43c40b991cf013a505a043d1c7014e03948ed80b5015e0114043837d0736474c8f080392f69021e05380ff01ca476c057800d1e9a3d1c23a90992a52413c49d80870b3103fe07291db001a3f7407f815d19e243c408591c7021e045c277410f81ca476c1be839d23b2215c8f0410b81ca476c07f8cf121e203f47ee80b5015e0034096807d06fa0e741cb810b23b24784ad59621041608142469199235e025c25e40ff81fe3f74053816701ca476c05a80af02ae43c4087812d073a476494d88a0825b03948ed800d022e28ea087d1c7015e42647ee80b5014e00cc0ab90f1021e03fc8e9929b2c9a0d24b0c804501f61cf43a3872511da0b5c0964157a13203fc07291db034200347a6815702e605c48e3819109de02741994191814e059c07291db073a0e5c8ec91e123aa2284292872e82e703948ed800d1cde477a0b8c1570d8a100a07fcfdd23ba03948ed80af034200347a6839b01fe43c40ab978709de02741998a3909fe49f415340ff81ca476c05a80af001a03fc25e848d02e103fe07291db0736029c05a80af001a045c4178a3b0932471c84c817301fe46bc94d964d076e5dcc1ab83ff138905ce07e80850e8a1d3c0b94171810a1d4208bc0fd016a02bc246810b025d043e08780a781aa033c053410f81ca476c087800d1e9a045c0a2d5f9004627ec23a411782ce02bc0d0811682171d0c085411793322932087c0af135a4262053c0a71fb9042e3ad929881cb03940578a5081cb477c26081a1001a4774087899901ca473c00484b50215043e8ee91df015e0034087913113de33c48e790f1001231648ec856d091a12448ea8117020a0cfa08bccf121e254a482791df015e003428d838d0ada201c24685110a1e1aa41f983ab135e0edc4fe410fa3ba0034a46810f239e0024085c3e90605042639d875d127503fe165813f299d03ae8f0800d071e0e2c1c291d923a6475423695210672) (ReplayFast.packedGroup 6 0x5347b38519264a482c03d814501e6415c1db83d52ce247ecbc4872f0f7a073a03dd179240e482c99291e9215605347b3800d00f6083438b80c72d561cfcbc494eb228103ce8f490ab006a481c079920f2f4608443918e210ff65e24bbc86830ab218842d140fb828247a467890ab006a129490384b123fe0e0c0249179091a02e405581ad0a324c94acf920b20ae5a6c8a080fb032a483cbd19679265e1cdcbc494cb07e611b20d6d20b0d9e00ec4db4141894a02ac8bc8141264a4edc8a08a51032a4ed482b80232cb1050605584a5017b482c01d8ac48173037406a80cf24063facacf9056815733c44ce879f08a1028e35a82950005020e1c681df29d2480a03dd05722f247a400680b9032a0d2c9069141010646dc12181072c0e481c019905702aa08348bc814b01b64bfc48a807b00e647fc1c180ab0f1a02f428c93250c420502041c1072c0e481c8bc800d0106026c019820d01b64bfc48a91ff123202ac3978519264a59c405183b7046a1e5c97992928173020c04d800d0296036c0d680b90eba08fc1219317236e028ca77823483ff49f428241fb828612448fd920f070a00cc02281fb239e080c1a982b70f721ed417f836b11e215bc2b8859107e646dc0ff805e8407011490791fb0922050c0fd91cf09820e14019820305fe1fc426c97a30b361c4406a833122f1080e0fd91cf070a00cc1b588f10ade15c42c3858b07e646dc71081ffabda033482b41fb870a00cc06b820f0e421c4471087bb05fe0d4c2c3836a83f30374067920b2406575482b400f822247a414a9369022a08fc0a58213236e0b2c101800f0ebe1f2406d80cf239e22a482b41f1a3d2084490741ed80920554af791fe83c73d9c06c80cd2406078605d905683bf0e0c1c491ff067247ea0edd1a303fe46da0ecc40129d5075e1748a750579073e19b837f069d072698b881e815701241c180aa80c7086403141bb8a6202ea0d2c4ef0d5a13da0cdc7611841059e1ce94f082af08540314145888a07e4b65840d07b2094a087c1c508160bca062cabb159a19cc372885b24e60314541942714d1031642d927309920c64538980b14be179c00a8639084a043a03fc5370075009ea5795bf004d00f60dd88db007a0c34000807f13c24b2c9c88a05159900f61f7803d272217ec310831503b6276c0f18b8d1a4a31f4438826b043e210c1ac97a52556091c7188dd71022383203fc51900fe03141258315272200f41f781db03b2106c66840c5862a00045c993911c6a0fbc01e85fb018a1bfc43787eb10e2206464181d72d9e13c471e8e130d66304495591670f2a185c6ee40c580024c4c1f7407f862a00f400080c500fe0c9454c800c80ff000406293911c6a00f418a83ef25da21c440c8c831a565b3c71e886f0fd62e4c2788e130d660eac234800705120c340ab868110e61c6c3f285190c42135c15e8111067653b4a7784892dbe07b403d807325ba0d0c03f85f5149503169c883ef007a276c437851904961a541a3851904961f9440594190f9e359416a84d702225c9c7068dd728d638c201ec001007a073c4db80c5007a0edc1f78001028a390c0b383f3062a06ec26686770d2a281c5018c810c12072437f41679722069c0dd87131bb505160e7830d00021de40ef40c583760fbc1868001007a0edc0e7825715961bd418a8a710c1219c493e87790daa29dc5668ac7113a226434a9537099a152437f814510de0374405829925820b7c3e788470aee11ac108838f15922aec20392f6807b00f406280c9016a059c085803b0a6e2b2c0da830d0dea12e432d832925fe0b120b3c0c5019202d446d81ef27220c34b6f81e102ce1bd432d8c2503760c340cd8115214d066e186800119ae2f2c44f91cb0a6a0cc442f416782ce1bac66a416797fa32fc6ff81d323410326186920a818b0c34b6f84fd044e00043ed8acb000648f201ec30d007a0da43ed805d816a483201ec001007a13f4064805c807b0004186927d11b603142e082312dbe07841f781a52416390c34a86d5016a059c13e8e111c6636cc01e84c51195059e2e08315184a0c2444f81672b12068429b832913a6066a062c30d24fa5b7c46d81e1018a493c37c80b5034a196c61281ef113e0ca48e58c0e83df52bcadf803a8337472c5fa8afd03362f020f6ce2b17262b34ab88db483b7076c1f741e3800230446058c0f03b7276c43893392a7626fc0ed824b0375076e18692cb007a5ccc1bc41d993b621c499c9391192e34943c88bd683af000469541cb8a6a02fa05bc9b7016e0f3a0e4d53710de28640a241c7817e15120e0c1790c72151413c827700c904b6689806b1bee2fe42f381bb1ac607046fc80e503ad01ae0e58047955e00f402383111975011e01e81bb1ac62dbc0bd8169063e136c89a403d807a37dc68980470d762fe42f381bb2f3a358a023c1bb007a071c003804700d637e2023c1bb007a07046b1403d807a5efc6f980011bea27ac6f785930376358ca028cbb1e762fe201ec1bb0392000401e80471bf100f60e480011bea06ec6b1927d1bde344c5fc803d0ef22c4c65d403d97f237cc18c8b6f007a04b463741d7863231ba0e4c4ff155e06ec6b180b516de05ec0b4913c83772abc18a8c6f03760c5c0008d131bf21a8430481c917f106ee0dd88db062e37e418a8c6f1bea37dc35d917f10da)) (q (ReplayFast.packedGroup 6 0x23dc96986ed1eda5c24bbd939c806f0a4c0008a9e801f00ac90180312206006c855800f00fa0df41cd839723fe482c0318831091a12f4906804d25d600ac8bc8039241e47fc8fd92030062440c00d90ab027a00d40228077236e025c8d1820b006e175203bc035008a08144d34063a41e480c0189103003642ac09e80350e921d0c3ad920d009a129c054820f23d2473c1989179007224ea026c0d901a63faca949056801f00ac90180312206006c85580f9027a003c0b083a309ee123435a812f0e961d243d3804d23d2018c05691b702ae003410682e6809b00c4881801b215604f401a8045009a003490780df071e22da031c0312206006c855813d006a01148f4936900c6003406f820d25ea0e3c90740758062440c00d90ab01f204f424684a1025e47fc3a4805f87020892007c00f2416483401cc0d509fe001c3438002801f00e48a0802b240645e406e920b01aa13fc09d8163001d00e68bc801b2156060c015920301ba00c488180f9027a00e42468419025d00e68bc801b2156060c015920301ba00c48818a3b0b3200c48819179003642ac90180dd23d20b2c8db828b052a084c9b4402b805634e48bc402b805600b406391410062440c0c9920b18b23fac042801b215604f40a0848d24ea12f494d80a5076e1414abd8a08805b450400d90ab00f6482a015cd39005612340189103003642ac07c813d005a04bc3a1875b22f200e451b8fea80735a6c905402d80620d2cb55920c8057006c0168a9f007200ac9064039873a0004a84402d9a72007a015d17901725aac018834b073a440c00d90ab01f204f451d87c92be2003e8f480312206006c85580f91eb21f249b4800f0eb61d0c9a382cb124100a60848118803700e400d920301e200ac905401b803600e401891030052450402f80cb01de038c074800d20ae3fac0cc8033010e481c0a1838d015e0fcc1fb91ff0b8a47ec01687450e924c5c39c8c8f2c1e09a4af5402d803600a48a0805f019600e4077800d01c6415c0748feb0066021c903838d015e0fcc03b83f723fe0dcc01680312206066403a80fd02fa03ccaf58801047e07cc8db40f38072017c0748feb003600a48a080cb01de003407190570066021c903838d015e0fcc1fb91ff0b8a47ec1de807706e60cd490680312206066439b87bd03ea04842618b8a815f00c488196130e6e02dcb574087803600e490585351301017e9058039005732449064029a41600e400d965f2419006e01c9697241a00e40909141005247fc25784ab0062440c07e801b23f603dc9038389091a00e40ac8f67024e021c00382af02fa0a1c8d18749055247a4a7c80cb1b2d00a601880f706c2223407d401b80723d9c00d839b2416056429a80f28037483401c8121005202bc7f58ded0036324c01c401ba40e480c1c6801a805302bc7f580330062440c9038143091a00e40ac80451ece5a5c8a080fd00be1464265801b01e20e6402581e303fa1c443a1817d0332078200dc5190062440c01c9697228203f40199207028612340228f6724060364a91802b0052008c08295bf00361acc043817d0e924bd40fe81f103ee0ad40ed4087807200c488181991b2e038c82b405f80725a5c8a080af1fd600c48819207091a04940cc9057024200e40a680330062440c0a1804518460ca419387f9010e221c0f8805e829b3d9c1be838d0376480a092c03917160486295920a815f00e4057920a816f083c9074039a41a00e4028c0b5241500e6090914100a200e4903920d22f200c48818f6724162b149928c591fd605042468491016e47fcb598405072a1aac1b982b90d9600ac0038124828319a43a293170c960edc27e4121828204820a2c0d5000e56920a0c039007600c490680390a8a5aac1a58a5100a3483402880f5241501460288121ab4a001c07dd20b01ab526c27f40518072450428e920b18b245e4905803b0062440c0c99325171500e690691790062440c0228f6702ba035409381212c5611bc90582950056008c28e84a30a4e0144b0e95d3097a483c4b991fb0d6a0be40638039136247a206ad20d01aa149c90540d5958a482c8bc80c702ba48340189103027e01147b3962b00a245048ff819301ee13bc24c84bd02ce0df48fd9203241e00e401b91a301aa5ed48f440f7a41a3d9c251846e81e7069423740d585f25462063c0d503f23faa055c571236d00c6018920c8107282c8a0407b98b2282a018c82700f600c40418feb01ae0ca48e7403180623fac041c07b0156482a018c0f323d2481c0a780fb018e450403d8153006247fc25880832cea564401580f7215653a4901814103b20ef48fd81ed03e2576a0a0c03323d2481c0a7978903da57bc0f8964120ae1c841db969c806303ec8a08085006603cc8f49207029e031c03d80490706050448c92f50e461cbc39f87fb014a0edc0a28cf121565e2401897472416468c14a852b06ba084c125920f0ab246dc2b885a0828b03cc8f49207029e0e0c019804902824bd439f80fb228253ac67890aa828303cc0f840fbacfe01ea079c32700f5031e03d8cf1215645049058a0b015703a447c407b80f655dc055807b25d245e40638519104e4c949058f672282065482b8145066502ae0558a50818f209c05580bc80f745e405c80ab091a129425891ff19e2050407d8feb035a481c1c1804922f2) (q (ReplayFast.packedGroup 6 0x2d1c14180630cf62e32031c5e51376088c5884043837a00e600a803904f209dc19280430da101764fb971880a724940bb4051816a13fa027c5cf01d50136299807e808b052c137403984f209dc1928043007224e2021c0650d9d00e6192827904ee06443674037972605a46c040358d4e4c42018c31112d100b625d8b94803f54a400f82508057103c15080eb074d007e517801f2f52008ca91401f81c60c9c517832323ce33c487f8d97003e48140168507082a00aa016c0e3145e0c8c9028cf121fe0c9c8f38d970a76102425b802ba3fa124490286cf24121adc7094029adae35fa00fc0e302b20c8c6cb85390a5e007c67890ff0652075450789a11a51007e07181591b2e0984a4f80c1004a008c091801f0cc60a249c0831c803f0c8c249401bafe22f7a007c09d2879002e005800f018e45e2007c00b1ece003c82b80d3019a03449018feb239e4834298920b038a18b4087400faa52002c7f580d924063d9c906840d0a624bac24d400b8056003c00f93252942006c00780292f1200ac90384c3003e480c906838d24164c9400590570062440c85580f9027a00d402282d503e21c443a1817d0332014c8a04029801e00ac90685190062440c00d90ab01f204f4014811902360a5400186cf0056003c00f8327264900a600792070062440c00f9203071a006c855813d006a011439f92f503e200c48818045003642ac01a813d001e481c00f9203071a1cfc97a802b264a0cc405b800c803f4834005802b0a3200c4881801b215603e409e8043005a45e41a5801f005100b601585190072010c01691ff072a003c90380312206006c855813d008a03c422f83b7006e123426385c506e647ec19a80c300c6237a01bc02b0a3203c4021800f240e00c4881801b215603e409e804500f600dcbfa81f0805b00e4005802b0a32003c90380312206006c85580f9027a01141c18491241a010c01b804d01e200b48fd804f00a20edc210810d0f760a543f980030d6a1362028c0f125d6117a027c00f240e00c488184910706006c85580f9027a4cbc027859b241d013600d90ab0062440c1a5801f11c5010e212800f240e006c855978908fe482c1ea81ff042d00e600590570056146400792070062440c00d90ab027a0fcc028804d23fe124439a834b03324834078914100ba5e241cc802d0116482c7f58039008501760058031001e481c881804d23fe12441f99057003642ac0288735069603c4906802b0a3203e409e8045006e00b48fd88f10f8a0bfc39d87f10232046c05184d8806f00d471086b5006d01460079207070647fc026c4052419002e005920c805b0e6403b400b8056146400792071ece002c1be838d0176480a005c02b001e00b48ff804d24064c9400588ef2b11002e071800f240e00c48818491003642ac09e8035008a450404083f32a523fac028807d0016483c060802500ba1c4417f81f301560db202ec07503e10146028802b001e481c00d90ab0062440c03b80f9027a00d40228187010a576c02e833504590206005949e80ef07f4031c1f102be012a02ec0352d5e595a005c23f0062440c00d90ab027a00d4022920f001609648e7404d801e481c01891030a32006c7b3840d29ca02ec7f583992f1207ea016c02b0a32003c00d90ab0062440c20a802d009a01748bc93252d56039c1ca845f241645041ea81932f12238a02ec02b082a14647b380e32cc61c34bd495fb1fd6527c8a0809300ba0e5405d405d9ece480c9058051011a09341ef964080a3003c0189103003642ac09e91fb2f120ef40ec404d805a105428c800f240e00c4881801b215603e409e848d098657bc8fd81190e7e1cc43df804d24064c94b3197a91fd60204b1d404d81ce0e54b32845f066a0edc0fa402d801e00b402e93248057003c903801b0062440c03b802b241a12448ff8051009a017600d90ab2cc61c34041402dad5600b2028c02b091a00c4906805d20ae440c02881992282597c9054051a41a01445c5405d80620d2c90580f5171500ae03b800f240e00c4881801b215603e403d802b00ba56e403183270695018e031920d01c6482c29597f480bb01dc03d800f240e00c4881801b215603e490580870c02017412540878062021c031834a810f482c906852b007100ae03d800f240e00c4881801b215604f401a804503e21c9cb39802b049501ee00792070722483a03bd20b00ee224c5624077801e02f203ac20f0662473a007c00f00570174905400fa41a003c905817b007a13fa007c00f0056480c0189103003642ac8a0807522f203744814075a28201d4007802b2406006c855816100ee29446568a0a80ef00c4881801b215603e409e80450332415caec949f06520c9c7f58a0b082a00348f480d923fe083478a40758062440c03b816100ea23bc8a0819900f501d603a8a5080f730e482b407580ee006c85580752282482c50580e9013d01d603b81610056480c0dc80e300f601d482b4077801e00ac90180312206006c855917901ba240c8a0807720ae0d2c03a807b82f60c6c28840778062440c00d90ab22f2037411f80f9027a011403181190e7e1cec3c5875d03660964130800d236e08042cf843704d9018e00d804daa52114201bc0352bb64bd4001873f2ca5003e0189103001e00dc8bc819322820d2c0159529241613fc06a927d09fa) (ReplayFast.packedGroup 6 0x4b412580470a41012e01e8070808f000c01f87fd248651fa021c03f000600f41bb400380722b4401c804b0086000c00089b7016a006a021c3ef00861de4000851902f600e40c4805a8087010c01c8c148087000c00d803907de02840218431031205ec8a48c591f81010e72380398566010c00183ef008e33e45eb80a10072325c0328b32808f010c001801b076e0fbc01f84fd008e02d40b593e9063231344048d7c808700e400183ef007e0004021812d02d60acc18c8c97187a022411182fd01422f5a021c00307de00fc18c8d7b1946313433c812d056604545ef830f014217a410f8a65129d000e1f7804300d200e4035807519f201d400184f913b1000e03a82b30002000c9f483191afa328c626803f05b209fc982804f0b1a35fa03ac03f00ea05ac096407585660004692868d273e05ec044805a80d70acc6a38039001600fc000812d02d601ac9e28c9503462f4c140811502d208841488c3303de01d483d406b9e6a00fa034c3ef00023424021806907de00043c4806b0d1a38e2035c06b00024e7c4db954d182a088466d8281022a0a445cb406980860fbc6c78d530d1a4e7cc0b83ef152a05ec5a88189007e00046c48003034e448c1498d6d0496452a021c3ef008636146a3954d00d200fc18c8c4d1afe328c14d8bde80870fbc00089c1056601a4021807909f205ec044914e80f30accaa6803f0002000c0bd80790b264554044c169093901e69f48d29005205ac701858722a1010e0348039195e0acc01f804316262f9a021cbd31a522cb40b4804280d30acc027c0250f65012e1f781aa80870a043c882212f7900fe0008acd007e00f4000954d006e05ec02184f900b5010e01f803d2a9a05ec000803719ae4f14096811520ee007c2bd95bf112a051c5a688ad174500fe01e803f0002360201fc03f0002304201fc001159a00fc00080a10086605c0968cd704420bd401b82fc8087000401c8a04807f00046da40398622002a002c0130c7200fca3080130dba0094678803902ba02045628a51009623542828145075a17bc0024039864a00fc14482bd000e00e4021404b93ba2b1201fc289064a0afa01cc1970385004e0098039062e001c06a8938802700e418b803f00260a2404a818f11ce0ca40da8ab7008753b4184403f8112144201cc3170072116c226845728c2144c3c340398512010c184803905d2075cb4b88e6807300e4144804306124bfc009811700960e54223803e808700e4144800704562adc034819703ba08ba01cc0430452013c009830705d6135c0a88159066600e4379404385120c2436e82eb09ae05642af82d305d6135c08e809880270a24021925f0512010c15f81630586086c009404382ba010c00982892a5e075a021d52f008501a610e848680a733c44f94025864200949054039804a09dc01c832900d206342a2862f08a65adc3168117012e01e408e809304ee0ca401c8069031a00942a281170c5e114cb5b862d012e01e408e830b00a6094204bc329241626f4195892502ca041c04c80a681272754492828480f30ca401c8069031a00942a284532d6e56941284069a47a00960348025065200e404e843480d30ca401c809d2d3e11ec012c02500f20ca4a57803b171600e404e88d5065200e404e806918b23fec8a98185231901e63bc802509fe0ca401d81a9017e2e52034c925004a0ca4b15803b171658ac08083290072027446a862f0c5a00ec190807905a6025c1e696df076a01a42804079860e014a012c3290072027413a8279004a33c403c4025804a0ca4b4f832108a100961948039013a009446b8cf106520c844ce4025813e09d413c80c123ea0094011809300d213fa04fc3290072027413a8279007606a4190809f0146235caec80c1132a1eda051c27919e25becb288148813f0c84194803b00720274b4f962b113d027605a818c812f23540bf82d2811b0c8c905408b807a04b429d9797278a5de41eb817b145d02161778084810f0c044ff408585e2045c0e040838002008428140818076151203fc0bf0a8101f6085853e80ef0ca431c401b876e550400d81a100fa006c0d0807704a101f6aa3896913e501eeaa094af0a89019611083450e3e28ca00dc06500ee02848a7803d003501de064817a80eb0c340bd4065876e1bec8c440638626002a030c2ed00720184491833280c308fc18580350639010e01c830b026900d630780390b6600d40bc8327007218e4367841d2c3e3f0c1d1403580860c5c0b886a9000200d46c18061025a1b2400382aa80c30c5c00080351b0605c416a82ed061e35ec651891317bd00d602186a925de05c418c8001006a01846db8c851c2a38dc696980b0a1a14243d78ddf1c5a04b43e8854680c304b40218171025200d435492ef063219f40f4886310b61f44939806118ee31f4286850918d231ec1e08c5e80c3010c0b88129006a00e4b68980b192e34640078134806b018c01a80610506190c18c804300c601942f281e910b630f493982fb1501018603180430d5205c418c8035025201d463e867b00c101d6111935713761eb433d8e671a4900d618c8001190a34b4095800104460b8c01a81e526c238fa032ccff18be04ac11182e3006a3ae46d8406380860c5c0b8831900022ccc5a3828300c62d745858b550cf60e92031c001172a0c640b883171666)))) (q (q (ReplayFast.packedGroup 6 0xc5c01485d906322d1c58880e51665023e014841f04760d9c01bcb97005700ac0148b4716660c5458892e510da1c54a598afa805700ac01440158052005401b406f80de00da021c043006d021604280368027004c01b4005800a00da041c083006d00d601a8036811304cc01b407fa97e00da03bc96f006d00e601c803680e716cc01b406191d200da02cd001006d015e3078036809717ac01b40458c6600da020c639006d008e09b813900e6008a009c30b002500e62f783b0806f04b469480391c8e00dc33e9431296d00e601c8e430a9e0c6401b8041190222ac66a40418d523b7201cc3a90a9d009e26b831c804b0c84005402380460302010c3230611005601380210d6a14643108a51006a00940bc800d00b2462406d808523e60834022814b296606c4431885b0ebe1d843e892430f461e2c172826d25ca2d7c00a8638804f009c0148039172601045b2804b16da015c0168b7c80af19ccbf2404b8096009c01c802917262dfc9e488610fca17ac3698699098a11ac6dd800700ae0a6459040579f2a072c7c7404b809601045b28027172600a4339803917025f940168ba6809700e40208b650742009c01485e5172604b49e48d07069a218c3e883c915f202845284041804e2e4c0148039025a2dfc683825b1719009e01c8029172619cc013946b272604b45c788632672096c9d58b8c804f009c528403980522d4c01c804108a6012c0d7854503525922025c45300ed010622985ef172601045db8b650a2e17147ce807f109e0f74309949e80832dfc02587e9120e02fc29a8041025a13147c9404b88a6145c03b807e807328b45a94015884a11245e78b6480232aec0088061007200540258a8d00ae4fb402f4061951a015c00a8061177a0b34542406180222b4202bc015002201a45358a6f10d2298a00ac057002a01a4047867b14e226a4605401580ae00540088a8d0126000403080890cf600e45de805e81272a1c5de8aec80c301844d48a7081132b745de8d2480af00540088a8d011229c4047809900ae179c0498aec811f0044546806901362f5a044c011011201a45eb8a6f0d4226a43bf945281132a34110801100ae00e454589a905060f0a02bcbbd00be015c38c93a8802b0044546885315a100465408a8d063229c4008806b0bb2123400a808f159900561968a8c802301ac008831914e1004604e8a8114a2005404a8a8d013e05bc0b68899113a2b3433980892ff604ac35382830dae1eb43d8879d08e21d64a0f82d103d6090c16e80110336067204fca51044620840cf87ad0f3a04c4a0f409d951a14642468acb012a0312047c367011d025635480948137602c983886710ea518c9728ab8813300e4034866d00bd025e11d8000812b3b74000409380c2023eb688a7680af1a7c38140038daa087c2ff826b0bba496433f96d310c6560c11b877725562094322869d03a2275c12480570c52000cb3881c907650236003805481170a0c0704089802a003203ac075025901eeb7e9784802f016c00b406f8602001408f406380de44f2000c00100c501e600087d880eb00040ad405180020142038c00115d501ae0008ace80d30004536405f80022a22025c00115d1011e0008e4880730004577403780023912018c0010a0100b65c9812d062e0dba014c0011729009e5b28027062e00cc01393e9272a5f6c28c817b22a600a4000802d091a23144618b4716222e3c455801d00162c840078036804f00c400086dd0066123428c8b970072011c27086ad031e48f491c804d0a0604b49188027071a4f2c86183e10226222c30080652225011e5c98039172d010e1858004803f007c44a4033806600fea03800a807300041b18b948067000401e80390166123400f9063221e05540198043118600fa021c001091a00f40598039221e453c07e801f20c614648c480cf2b5604fcb27403fa29e03f47cc848d0a3214c429780e9245e48dc069838d02fa050cadc8749274a017c0fe9227095e009cbcb81b50725009e00080272a46001c0814033800202cc8a780fd003e05541288a2f1ff214c4297803312fa48bc91b832900160e340a1800d274a08347e791f2807b000401c80b3003e225a01cc00101660234029403180022e545cb8b470057125c59940018002011a00dc02b04c5000e10f87770d7e275a000c0010dfa00e2000c04300b600fc018806b007a000c0008d7b003602046bf84c1137d006e01e8bdf0ef20094b24812d194649fc6a34001807e000c34a804300d600046058b8d24c64c1c43a89db2f5a38cc6eb85ed004a446a000c0030086016c01f803100d20004025803d02f626f405a8434800300c401f805b000601a401e817b008601ec03c800100e2006c5f38075181d01ee000920a80d301a44df407980025504905801b19aa32bc03ac3212c91000601e8001006213e4b85863907d5012e01e817b00f602d40f787790622012a038c5e3044219d40e982812a9e1ebc3d687770f2608f4151809b037d016e191800a8063016c298804d007a010c0bd8071259627cc018825080e305ec0ba405b809a00f40bd80432a82016c4f98539011501ae93e8311278a07bc05a84f90d1a17c4021808f196602c4445406989820202032d67f2a06063a02dd4af03de56fc29f404f808e13fa025c0292279011e021803d009600fc0018917034e) (ReplayFast.packedGroup 5 0x36012804080072a04006800f151a004453b86c314ee000c37e801306160c54012800500ee0084b4b8327004d0046006880310da1c5492c8a66801f003417a829f002e2b32006c18b002e2a345668a810ce6396c0e68a628007000c008831514e20094006826b14cd000e00a8017062a005400b818b14e2005435a806b0016003c53b867f00065f7c5eb4015802a0c5c160806a802b2a3400a856115a10056546806b1f86005200ec531016a01ecb5580b519e214c444d80088037014c00f40158036007400a812d02d6277c41d8d270d5e18549eb88611f09007600a89d10259006e004831700ea0054096816b1a16005409686770036092c3c189b68037123436d851906320fe402d85090c2a063c00d808d004631fc48689090039008e2ec83172da2288a00dc881275a0aea00acc11008e0c5c6c0808b1a55001e0bd800180b63e7403c818f00120004033811111ae01e4a0b808d0052042a000c00119e200d2000d52900f2001c02689bd000201e4026807c800f0004a948079036e11840854001aa520024003801b0046018c000800900f2009418a831f0a8202fc4e180ff08c229dc02f801505b2020c0384023803601e4a0b81b68037001c000802300f201341398008800f01e401b80070a7a54a44de80110512006c2e0865480470c540114007806e001c004805504e500de00482bb00f2023401d403585760022016c0250abd00ae9478cc50abd00a6000801980160c04191847a802f025c008401594e209ac0344009801200dc36d8317002a005c0268a5100160c8c0bd818f04a21c2c0764017801200dc00a80170052016c0e34015802a002401b806d0059005600a8009806e002418b8000801300ac004801916a20c2c005401985ea00ac0048b3d00522c0c11094b310b649cc0c488208013023c00c93e914a200d4004800a8033023c01a8b93171e023c599801906323f0c5b280290ce62e2c012800d0d360124588831730262d1c01280570506099403080448093180c2a586730da61794a0e83a127a6218c430882b09a613543e887d51016252c93795732082035c024824119e90066599808f062e2e2c01486d301262d9418c801900961794a0e83a1143e218c5a28b8310f62c3a025cb650632015c00c8025009601cc6d2404b80ae0094264809516ae079c5aa804b0089025602b802500e5006601a8317169a384c5d48b170032205492a980a8127023c01a8b93171e023c0128b3300ae2e2c0498587008a012c5c64093804a01645a9869b005219cc012800d0bca4e4c103886310c2219426984c909aa2064405871b117e230442e8cf501b6037c291408f811e)) (q (ReplayFast.packedGroup 3 0x501c00588a90081002e00380b5002601943968008800f004c000800b000e01fc00e80408017002c009800100de05740c7801d0101002e0058013000200942af804300ba021430d400b8026001c00e800d0003002c00080b50026016c00a97852d3e004200ac00b00b6004c00080b5020200cc97480092416005497e8086802b4ba400481811135004e0058001007a0022008c00b000202d40088a0e80030054009800900024b4cb6c8101005e024402d8880802b33c4009c019000d004602d800900160134008818f003a006a008c1730017002c191803f009e006c004400f800657649d6805d00b200c2001c00300d5) (q (ReplayFast.packedGroup 1 0x4c1808005060e24940048007005a009401593b70e5a014402e9547011200e2005c00100260c040028007115200ac18a800e800f001c009804d0002) (ReplayFast.packedGroup 0 0x1800500b60c5c000400582f6004a000c00b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31707 : (runProg 6 (evenMask 217) (s31707,get4 s31707 0) p31707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h116 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31707 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,Z6887,(R u1 Z4 1)⟩,⟨(R u4 Z976 4),(R (R Z4630 u45 45) u109 109),(R (R Z7756 u30 30) u47 47),(R u4 Z976 4)⟩,⟨(R Z2003 u47 47),(R (R Z5156 u86 86) u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2817 53),(R Z5778 u106 106),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z175,(R (R Z3978 u78 78) u86 86),Z7077,Z175⟩,⟨(R u57 Z1242 57),(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2157 u46 46),(R (R Z5288 u45 45) u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2954 57),Z6002,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4206,(R (R Z7254 u30 30) u47 47),(R u65 Z418 65)⟩,⟨(R u95 Z1476 95),(R (R Z4919 u79 79) u86 86),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5448 u91 91),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z6310 u30 30),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4386,Z7474,(R (R Z651 u79 79) u109 109)⟩,⟨(R u4 Z1825 4),(R Z5023 u79 79),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2663 u116 116),(R (R Z5563 u45 45) u109 109),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3539,(R Z6662 u47 47),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3795,Z6921,(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),Z4679,(R Z7821 u116 116),(R u53 Z1032 53)⟩,⟨Z2028,(R Z5186 u86 86),Z2028,Z2028⟩,⟨Z2859,Z5811,Z2859,Z2859⟩⟩,⟨⟨Z248,(R Z4026 u78 78),(R Z7129 u30 30),Z248⟩,⟨(R Z1311 u30 30),(R Z4845 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2220,Z5331,Z2220,Z2220⟩,⟨(R u57 Z3012 57),(R Z6086 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4254 u91 91),(R Z7303 u46 46),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R (R Z4944 u45 45) u79 79) u109 109),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5480 u91 91),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3351,Z6382,Z3351,Z3351⟩⟩,⟨⟨Z758,Z4478,(R (R Z7528 u30 30) u47 47),Z758⟩,⟨(R u53 Z1874 53),(R Z5043 u79 79),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2690,(R (R (R Z5664 u45 45) u106 106) u109 109),Z2690,Z2690⟩,⟨Z3581,Z6716,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3837,Z6952,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1132,(R (R Z4734 u78 78) u79 79),(R (R (R (R Z7852 u47 47) u64 64) u116 116) u128 128),Z1132⟩,⟨Z2056,(R Z5216 u91 91),Z2056,Z2056⟩,⟨(R u57 Z2917 57),(R (R Z5831 u45 45) u109 109),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4087 u79 79),(R (R (R Z7169 u46 46) u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1338,(R Z4873 u78 78),Z1338,Z1338⟩,⟨Z2242,(R Z5381 u106 106),Z2242,Z2242⟩,⟨(R Z3078 u64 64),(R (R Z6166 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4294,(R (R (R Z7361 u30 30) u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R u65 Z1703 65),(R Z4968 u79 79),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2504 u128 128),(R Z5505 u91 91),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3420,Z6474,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z840 65),Z4549,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R Z1945 u46 46),(R Z5069 u86 86),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2741 117),Z5697,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3641,(R (R Z6778 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3876,(R (R Z7030 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u95 Z1172 95),(R (R Z4757 u78 78) u86 86),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2079,Z5252,Z2079,Z2079⟩,⟨(R u121 Z2937 121),Z5861,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4157 u45 45) u86 86) u109 109),Z7202,(R u68 Z361 68)⟩,⟨(R Z1415 u32 32),(R Z4895 u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2274,Z5403,Z2274,Z2274⟩,⟨(R (R Z3179 u46 46) u64 64),Z6250,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4330 u91 91) u106 106),(R (R Z7422 u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1765,(R (R Z5002 u79 79) u106 106),Z1765,Z1765⟩,⟨Z2585,Z5541,Z2585,Z2585⟩,⟨Z3472,(R (R Z6562 u30 30) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R Z915 u86 86),(R Z4583 u106 106),(R (R (R Z7687 u64 64) u116 116) u128 128),(R Z915 u86 86)⟩,⟨Z1968,(R Z5111 u86 86),Z1968,Z1968⟩,⟨(R u53 Z2759 53),(R (R Z5731 u45 45) u109 109),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3707,(R (R Z6838 u64 64) u128 128),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R (R Z6900 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R (R Z4637 u45 45) u109 109),(R (R (R Z7764 u30 30) u46 46) u116 116),(R u4 Z984 4)⟩,⟨Z2010,(R (R (R Z5165 u45 45) u86 86) u109 109),Z2010,Z2010⟩,⟨(R u53 Z2821 53),(R Z5785 u106 106),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3986 u78 78),(R Z7085 u30 30),(R u65 Z202 65)⟩,⟨(R u121 Z1268 121),(R (R Z4811 u78 78) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2161 u46 46),Z5302,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2974 121),(R Z6018 u47 47),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4221 u45 45) u109 109),(R Z7280 u47 47),(R u65 Z427 65)⟩,⟨Z1498,(R Z4923 u79 79),Z1498,Z1498⟩,⟨Z2433,(R Z5453 u91 91),Z2433,Z2433⟩,⟨(R u95 Z3256 95),Z6330,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z663,Z4394,(R (R (R Z7485 u46 46) u64 64) u128 128),Z663⟩,⟨(R u4 Z1833 4),(R Z5028 u79 79),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2669,Z5571,Z2669,Z2669⟩,⟨Z3545,(R Z6674 u46 46),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,Z6932,(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),Z4689,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u117 Z1064 117)⟩,⟨Z2033,Z5196,Z2033,Z2033⟩,⟨(R Z2883 u64 64),(R (R Z5819 u45 45) u109 109),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z254,(R Z4039 u78 78),(R (R Z7135 u30 30) u116 116),Z254⟩,⟨Z1317,(R Z4852 u78 78),Z1317,Z1317⟩,⟨Z2225,Z5337,Z2225,Z2225⟩,⟨(R u121 Z3026 121),Z6101,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z493,Z4270,(R (R Z7319 u64 64) u128 128),Z493⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z4951 u79 79),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2482,(R (R (R Z5484 u45 45) u91 91) u109 109),Z2482,Z2482⟩,⟨Z3357,Z6406,Z3357,Z3357⟩⟩,⟨⟨Z767,Z4502,(R (R (R Z7563 u46 46) u64 64) u128 128),Z767⟩,⟨(R u53 Z1887 53),(R Z5048 u79 79),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2724 53),Z5675,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3589,(R (R Z6730 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3854,Z6976,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1153 u31 31),(R (R Z4739 u78 78) u79 79),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2064,(R Z5225 u106 106),Z2064,Z2064⟩,⟨(R u57 Z2922 57),(R (R Z5835 u45 45) u109 109),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4104 u79 79),Z7177,(R Z333 u79 79)⟩,⟨Z1344,(R (R (R Z4878 u45 45) u78 78) u109 109),Z1344,Z1344⟩,⟨Z2248,Z5386,Z2248,Z2248⟩,⟨(R (R Z3100 u116 116) u128 128),Z6186,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4306,(R (R Z7387 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1723,(R Z4973 u79 79),Z1723,Z1723⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5525,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3427,(R (R Z6490 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4558 u45 45) u106 106) u109 109),(R (R Z7648 u30 30) u46 46),(R u65 Z854 65)⟩,⟨(R Z1949 u46 46),(R (R Z5078 u86 86) u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2745 117),Z5704,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3647,Z6787,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3880,(R (R (R Z7036 u64 64) u116 116) u128 128),(R u68 Z163 68)⟩,⟨Z1183,(R (R Z4761 u78 78) u86 86),Z1183,Z1183⟩,⟨Z2083,(R (R Z5260 u45 45) u109 109),Z2083,Z2083⟩,⟨(R u121 Z2941 121),Z5866,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4174 u86 86),(R Z7225 u116 116),(R u68 Z371 68)⟩,⟨(R u96 Z1431 96),(R Z4899 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2285,Z5408,Z2285,Z2285⟩,⟨(R (R Z3183 u30 30) u46 46),Z6270,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z602,(R Z4345 u91 91),(R Z7431 u47 47),Z602⟩,⟨Z1788,(R Z5009 u79 79),Z1788,Z1788⟩,⟨(R Z2609 u116 116),(R Z5547 u106 106),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3495,Z6602,Z3495,Z3495⟩⟩,⟨⟨Z924,Z4597,(R (R (R Z7696 u30 30) u64 64) u128 128),Z924⟩,⟨Z1972,(R Z5131 u86 86),Z1972,Z1972⟩,⟨(R u53 Z2763 53),(R Z5759 u106 106),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3718,(R (R Z6846 u30 30) u116 116),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,(R Z6907 u30 30),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),(R (R Z4643 u45 45) u109 109),Z7797,(R u4 Z990 4)⟩,⟨Z2014,(R (R (R Z5169 u45 45) u86 86) u109 109),Z2014,Z2014⟩,⟨(R u117 Z2835 117),(R (R Z5792 u45 45) u109 109),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4002 u78 78),(R (R Z7094 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u121 Z1280 121),(R Z4823 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z5311,Z2198,Z2198⟩,⟨(R u121 Z2981 121),Z6034,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z440,Z4230,(R (R Z7290 u47 47) u116 116),Z440⟩,⟨(R u96 Z1539 96),(R (R (R Z4929 u45 45) u79 79) u109 109),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z5463 u91 91),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3323,(R (R Z6346 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4406,(R Z7491 u30 30),(R (R Z678 u30 30) u46 46)⟩,⟨(R u4 Z1838 4),(R (R (R Z5032 u45 45) u79 79) u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2675,Z5582,Z2675,Z2675⟩,⟨Z3564,(R (R Z6686 u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z6941,Z35⟩,⟨Z1077,Z4694,(R (R (R Z7841 u47 47) u64 64) u128 128),Z1077⟩,⟨Z2044,(R (R Z5200 u45 45) u109 109),Z2044,Z2044⟩,⟨(R (R Z2906 u116 116) u128 128),(R (R Z5823 u45 45) u109 109),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4057 u79 79),(R Z7150 u116 116),(R (R Z279 u78 78) u86 86)⟩,⟨Z1325,(R (R Z4861 u78 78) u106 106),Z1325,Z1325⟩,⟨Z2233,Z5356,Z2233,Z2233⟩,⟨(R u121 Z3037 121),Z6126,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z517,Z4278,(R (R Z7342 u64 64) u128 128),Z517⟩,⟨(R u96 Z1649 96),(R (R Z4957 u79 79) u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2489,(R Z5488 u91 91),Z2489,Z2489⟩,⟨Z3376,Z6426,Z3376,Z3376⟩⟩,⟨⟨(R Z783 u32 32),(R Z4513 u106 106),(R (R Z7587 u64 64) u128 128),(R Z783 u32 32)⟩,⟨(R u117 Z1909 117),(R Z5054 u79 79),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2729 53),(R (R Z5682 u45 45) u109 109),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3595,(R Z6744 u46 46),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3861,(R (R Z6991 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u95 Z1157 95),(R (R (R (R Z4743 u45 45) u78 78) u79 79) u109 109),(R u95 Z1157 95),(R u95 Z1157 95)⟩,⟨Z2068,Z5229,Z2068,Z2068⟩,⟨(R u57 Z2929 57),Z5839,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4125 u86 86),(R (R Z7187 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R Z1364 u31 31),(R (R (R Z4882 u45 45) u78 78) u109 109),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2258,(R (R Z5391 u45 45) u109 109),Z2258,Z2258⟩,⟨(R (R Z3104 u116 116) u128 128),Z6214,(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4314 u91 91),(R (R Z7395 u47 47) u116 116),(R u68 Z574 68)⟩,⟨Z1735,(R Z4978 u79 79),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5530,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3445,Z6506,Z3445,Z3445⟩⟩,⟨⟨Z875,(R Z4566 u106 106),(R Z7665 u116 116),Z875⟩,⟨Z1957,(R Z5087 u86 86),Z1957,Z1957⟩,⟨(R u117 Z2751 117),(R Z5713 u106 106),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3675,(R Z6796 u30 30),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3884,Z7048,(R u68 Z167 68)⟩,⟨(R u96 Z1213 96),(R (R (R Z4776 u45 45) u78 78) u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2097 57),(R Z5271 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2946,Z5954,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z378 68),(R Z4186 u86 86),(R (R Z7237 u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R u96 Z1439 96),(R (R Z4904 u79 79) u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2291 u106 106),Z5412,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3204,(R Z6286 u116 116),Z3204,Z3204⟩⟩,⟨⟨Z620,(R Z4356 u91 91),(R (R Z7443 u64 64) u128 128),Z620⟩,⟨Z1808,(R (R Z5014 u79 79) u106 106),Z1808,Z1808⟩,⟨Z2623,Z5553,Z2623,Z2623⟩,⟨Z3505,(R (R Z6625 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z950,Z4609,(R (R Z7726 u64 64) u128 128),Z950⟩,⟨Z1976,(R Z5137 u86 86),Z1976,Z1976⟩,⟨(R u117 Z2784 117),(R (R (R Z5763 u45 45) u106 106) u109 109),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3725,(R Z6861 u116 116),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R Z6913 u46 46),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),Z4657,(R Z7810 u116 116),(R u68 Z1008 68)⟩,⟨Z2024,(R Z5174 u86 86),Z2024,Z2024⟩,⟨(R u117 Z2845 117),Z5802,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4017 u45 45) u78 78) u109 109),(R (R Z7117 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1291,(R (R Z4839 u78 78) u106 106),Z1291,Z1291⟩,⟨(R Z2214 u47 47),(R Z5320 u91 91),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3002 57),Z6054,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z462,Z4242,Z7296,Z462⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z4935 u79 79),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2454,(R (R (R Z5473 u45 45) u91 91) u109 109),Z2454,Z2454⟩,⟨Z3335,Z6358,Z3335,Z3335⟩⟩,⟨⟨Z716,Z4418,(R (R Z7511 u64 64) u128 128),Z716⟩,⟨(R u68 Z1857 68),(R Z5038 u79 79),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2680,(R (R Z5655 u45 45) u109 109),Z2680,Z2680⟩,⟨Z3570,(R (R (R Z6700 u46 46) u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3829,Z6946,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1099,Z4714,(R (R (R Z7847 u47 47) u64 64) u128 128),Z1099⟩,⟨Z2050,Z5207,Z2050,Z2050⟩,⟨(R (R Z2910 u116 116) u128 128),(R (R Z5827 u45 45) u109 109),(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨Z302,(R Z4068 u79 79),(R Z7165 u116 116),Z302⟩,⟨Z1330,(R (R Z4867 u78 78) u106 106),Z1330,Z1330⟩,⟨Z2238,Z5369,Z2238,Z2238⟩,⟨(R Z3073 u64 64),Z6150,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4285,(R Z7357 u30 30),(R (R Z545 u79 79) u91 91)⟩,⟨(R u65 Z1689 65),(R (R Z4963 u79 79) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,(R Z5498 u91 91),Z2498,Z2498⟩,⟨Z3386,(R Z6454 u30 30),Z3386,Z3386⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4529,(R Z7610 u116 116),(R (R Z806 u78 78) u79 79)⟩,⟨Z1928,(R Z5059 u86 86),Z1928,Z1928⟩,⟨(R u117 Z2737 117),(R (R Z5686 u45 45) u109 109),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3632,(R (R Z6763 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3868,(R Z7014 u116 116),(R u4 Z151 4)⟩,⟨(R u95 Z1163 95),(R (R Z4748 u78 78) u79 79),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z2073,Z5234,Z2073,Z2073⟩,⟨(R u121 Z2933 121),Z5856,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4134 u86 86),Z7197,(R u4 Z347 4)⟩,⟨Z1398,(R Z4890 u78 78),Z1398,Z1398⟩,⟨Z2266,(R (R Z5395 u45 45) u109 109),Z2266,Z2266⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6230 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4325 u91 91),(R Z7401 u30 30),(R u68 Z583 68)⟩,⟨Z1761,(R Z4998 u79 79),Z1761,Z1761⟩,⟨Z2560,Z5535,Z2560,Z2560⟩,⟨Z3465,(R (R Z6529 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z899,(R Z4578 u106 106),(R (R Z7677 u64 64) u128 128),Z899⟩,⟨Z1964,(R (R Z5100 u86 86) u91 91),Z1964,Z1964⟩,⟨(R u53 Z2755 53),(R (R Z5727 u45 45) u109 109),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3689,Z6821,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3915 u91 91),(R Z7065 u47 47),(R u68 Z171 68)⟩,⟨(R u96 Z1228 96),(R Z4792 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2138,Z5284,Z2138,Z2138⟩,⟨(R u57 Z2950 57),Z5970,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4194 u91 91),(R Z7245 u47 47),(R u1 Z389 1)⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z4912 u79 79) u86 86),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2388,(R (R (R Z5423 u45 45) u91 91) u109 109),Z2388,Z2388⟩,⟨(R Z3208 u128 128),Z6294,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4366 u91 91),(R (R (R Z7452 u30 30) u64 64) u128 128),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1816,(R (R Z5018 u79 79) u106 106),Z1816,Z1816⟩,⟨Z2658,(R (R Z5559 u45 45) u109 109),Z2658,Z2658⟩,⟨Z3533,(R Z6646 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4621 u45 45) u109 109),(R (R Z7746 u30 30) u116 116),(R Z968 u91 91)⟩,⟨Z1990,(R (R (R (R Z5149 u45 45) u86 86) u106 106) u109 109),Z1990,Z1990⟩,⟨(R u53 Z2807 53),(R (R (R Z5767 u45 45) u106 106) u109 109),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3732,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,Z6896,(R u1 Z5 1)⟩,⟨(R u4 Z978 4),(R (R Z4633 u45 45) u109 109),(R (R (R Z7758 u30 30) u64 64) u128 128),(R u4 Z978 4)⟩,⟨Z2007,(R (R (R Z5157 u45 45) u86 86) u109 109),Z2007,Z2007⟩,⟨(R u53 Z2818 53),(R Z5779 u106 106),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3982 u78 78),(R Z7078 u46 46),(R u1 Z176 1)⟩,⟨(R u57 Z1248 57),(R (R Z4806 u78 78) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2158 u46 46),(R (R Z5289 u45 45) u109 109),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2955 57),Z6006,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4213 u106 106),(R (R (R Z7256 u30 30) u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1479,(R (R Z4920 u79 79) u86 86),Z1479,Z1479⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5449 u91 91),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z6318,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z653,(R (R Z4389 u45 45) u109 109),(R Z7475 u46 46),Z653⟩,⟨(R u4 Z1827 4),(R Z5024 u79 79),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2665,(R (R Z5564 u45 45) u109 109),Z2665,Z2665⟩,⟨Z3540,(R Z6666 u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3797,Z6926,(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),Z4682,(R (R Z7822 u64 64) u128 128),(R u53 Z1038 53)⟩,⟨Z2029,(R Z5191 u86 86),Z2029,Z2029⟩,⟨Z2878,Z5813,Z2878,Z2878⟩⟩,⟨⟨Z249,(R Z4030 u78 78),(R Z7132 u30 30),Z249⟩,⟨(R Z1313 u30 30),(R Z4846 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2221,(R (R Z5332 u45 45) u109 109),Z2221,Z2221⟩,⟨(R u57 Z3013 57),(R Z6094 u116 116),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4258,(R Z7304 u47 47),(R Z490 u106 106)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z4946 u79 79),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z5481 u45 45) u91 91) u109 109),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3352,(R Z6394 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z759,(R (R Z4481 u45 45) u109 109),(R (R (R Z7530 u30 30) u64 64) u128 128),Z759⟩,⟨(R u53 Z1877 53),(R Z5044 u79 79),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2692,(R Z5671 u106 106),Z2692,Z2692⟩,⟨Z3583,Z6717,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3839,(R (R Z6958 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1135,(R (R Z4735 u78 78) u79 79),Z1135,Z1135⟩,⟨Z2058,(R Z5220 u91 91),Z2058,Z2058⟩,⟨(R u57 Z2918 57),(R (R Z5832 u45 45) u109 109),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z329 u79 79),(R (R (R Z4089 u45 45) u79 79) u109 109),(R (R (R Z7171 u47 47) u64 64) u128 128),(R Z329 u79 79)⟩,⟨Z1339,(R Z4875 u78 78),Z1339,Z1339⟩,⟨Z2243,(R (R Z5382 u45 45) u109 109),Z2243,Z2243⟩,⟨Z3088,(R (R Z6168 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z555 4),Z4298,(R Z7373 u46 46),(R u4 Z555 4)⟩,⟨Z1712,(R (R Z4969 u79 79) u106 106),Z1712,Z1712⟩,⟨(R Z2505 u128 128),(R Z5507 u91 91),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3422,(R Z6478 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),Z4551,(R Z7633 u30 30),(R u65 Z843 65)⟩,⟨(R Z1946 u46 46),(R Z5072 u86 86),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2742 117),Z5698,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3642,Z6779,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3877,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u95 Z1175 95),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨Z2080,Z5253,Z2080,Z2080⟩,⟨(R u121 Z2938 121),Z5862,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4158 u45 45) u86 86) u109 109),(R Z7205 u30 30),(R u68 Z365 68)⟩,⟨Z1418,(R Z4896 u78 78),Z1418,Z1418⟩,⟨Z2275,Z5404,Z2275,Z2275⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6254 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4334 u91 91),Z7428,(R u68 Z592 68)⟩,⟨Z1771,(R Z5003 u79 79),Z1771,Z1771⟩,⟨Z2606,(R (R (R Z5543 u45 45) u106 106) u109 109),Z2606,Z2606⟩,⟨Z3475,(R (R (R Z6565 u30 30) u64 64) u128 128),Z3475,Z3475⟩⟩,⟨⟨(R Z916 u86 86),(R Z4586 u106 106),(R Z7689 u30 30),(R Z916 u86 86)⟩,⟨Z1969,(R Z5112 u86 86),Z1969,Z1969⟩,⟨(R u53 Z2760 53),Z5739,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3708,(R Z6840 u30 30),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,Z6903,(R u1 Z13 1)⟩,⟨(R u4 Z986 4),(R (R Z4638 u45 45) u109 109),(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),(R u4 Z986 4)⟩,⟨Z2011,(R (R (R Z5166 u45 45) u86 86) u109 109),Z2011,Z2011⟩,⟨(R u53 Z2822 53),(R Z5787 u106 106),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3988 u78 78),Z7087,(R u65 Z206 65)⟩,⟨(R u121 Z1270 121),(R (R Z4812 u78 78) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2162 u46 46),Z5305,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2976 121),(R Z6022 u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4222 u45 45) u109 109),(R (R Z7282 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u96 Z1527 96),(R Z4925 u79 79),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2435,(R (R (R Z5456 u45 45) u91 91) u109 109),Z2435,Z2435⟩,⟨(R u95 Z3257 95),(R Z6334 u46 46),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4397,(R (R Z7486 u47 47) u116 116),(R (R Z675 u30 30) u46 46)⟩,⟨(R u4 Z1834 4),(R (R (R Z5029 u45 45) u79 79) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2670,Z5573,Z2670,Z2670⟩,⟨Z3548,(R Z6678 u47 47),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,Z6934,(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),Z4690,(R (R (R Z7832 u64 64) u116 116) u128 128),(R u117 Z1067 117)⟩,⟨Z2038,Z5197,Z2038,Z2038⟩,⟨(R Z2884 u64 64),(R (R Z5820 u45 45) u109 109),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z258,(R Z4042 u78 78),(R (R (R Z7136 u30 30) u64 64) u128 128),Z258⟩,⟨Z1319,(R Z4855 u78 78),Z1319,Z1319⟩,⟨Z2226,Z5338,Z2226,Z2226⟩,⟨(R u121 Z3027 121),Z6106,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z512,(R Z4273 u106 106),(R (R Z7331 u64 64) u128 128),Z512⟩,⟨(R u96 Z1643 96),(R (R Z4952 u79 79) u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2484,(R (R (R Z5485 u45 45) u91 91) u109 109),Z2484,Z2484⟩,⟨Z3359,(R Z6410 u30 30),Z3359,Z3359⟩⟩,⟨⟨Z771,Z4506,(R (R (R Z7565 u47 47) u64 64) u128 128),Z771⟩,⟨(R u117 Z1900 117),(R Z5049 u79 79),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2725 53),Z5676,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3591,Z6734,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3858,Z6977,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1154 u31 31),(R (R Z4740 u78 78) u79 79),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2065,Z5226,Z2065,Z2065⟩,⟨(R u57 Z2926 57),(R (R Z5836 u45 45) u109 109),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z334,(R Z4105 u79 79),Z7182,Z334⟩,⟨Z1349,(R (R (R Z4879 u45 45) u78 78) u109 109),Z1349,Z1349⟩,⟨Z2253,Z5388,Z2253,Z2253⟩,⟨(R Z3101 u128 128),(R Z6194 u30 30),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4309,(R Z7389 u47 47),(R u4 Z563 4)⟩,⟨Z1726,(R Z4975 u79 79),Z1726,Z1726⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5526,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3428,(R (R Z6491 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨Z864,(R Z4561 u106 106),(R (R Z7649 u30 30) u47 47),Z864⟩,⟨(R Z1950 u46 46),(R (R (R Z5080 u45 45) u86 86) u109 109),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2747 117),Z5706,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3651,Z6788,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3881,Z7038,(R u68 Z164 68)⟩,⟨Z1186,(R (R Z4764 u78 78) u86 86),Z1186,Z1186⟩,⟨(R u57 Z2086 57),Z5266,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2942 121),Z5867,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4178 u86 86),(R (R Z7226 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u96 Z1432 96),(R Z4901 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2287,Z5409,Z2287,Z2287⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z6273,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z607,(R Z4346 u91 91),(R (R Z7433 u64 64) u128 128),Z607⟩,⟨Z1789,(R Z5010 u79 79),Z1789,Z1789⟩,⟨(R Z2610 u116 116),(R Z5549 u106 106),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3496,Z6606,Z3496,Z3496⟩⟩,⟨⟨Z928,Z4599,(R (R Z7711 u64 64) u128 128),Z928⟩,⟨Z1973,(R Z5132 u86 86),Z1973,Z1973⟩,⟨(R u117 Z2780 117),(R Z5760 u106 106),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3719,(R (R (R Z6847 u30 30) u64 64) u128 128),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3784,Z6910,(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R (R Z4645 u45 45) u109 109),(R Z7801 u116 116),(R u68 Z999 68)⟩,⟨Z2018,(R (R (R Z5170 u45 45) u86 86) u109 109),Z2018,Z2018⟩,⟨(R u117 Z2836 117),(R (R Z5793 u45 45) u109 109),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4009 u78 78) u106 106),Z7100,(R u65 Z213 65)⟩,⟨(R Z1282 u91 91),(R Z4824 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2210 u47 47),Z5312,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2999,Z6038,Z2999,Z2999⟩⟩,⟨⟨Z447,Z4234,(R (R (R Z7291 u47 47) u64 64) u128 128),Z447⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z4930 u79 79),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R (R (R Z5465 u45 45) u91 91) u106 106) u109 109),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3325,(R (R Z6348 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z706,Z4410,Z7496,Z706⟩,⟨(R u68 Z1848 68),(R (R (R Z5033 u45 45) u79 79) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2677,Z5583,Z2677,Z2677⟩,⟨Z3566,(R (R Z6688 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3826,(R Z6942 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1082,Z4702,(R (R (R Z7842 u64 64) u116 116) u128 128),Z1082⟩,⟨Z2045,Z5201,Z2045,Z2045⟩,⟨(R (R Z2907 u116 116) u128 128),(R (R Z5824 u45 45) u109 109),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4062 u79 79) u91 91),(R (R Z7157 u64 64) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨Z1326,(R (R Z4864 u78 78) u106 106),Z1326,Z1326⟩,⟨Z2234,Z5358,Z2234,Z2234⟩,⟨(R u121 Z3039 121),(R Z6130 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4281 u45 45) u109 109),(R Z7350 u47 47),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R (R (R Z4958 u45 45) u79 79) u91 91) u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2491,(R Z5489 u91 91),Z2491,Z2491⟩,⟨Z3382,(R Z6442 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z784 u32 32),(R Z4514 u106 106),(R Z7589 u30 30),(R Z784 u32 32)⟩,⟨(R u117 Z1913 117),(R Z5055 u79 79),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2732 53),(R (R Z5683 u45 45) u109 109),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3596,(R Z6745 u47 47),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3863,(R (R Z6997 u30 30) u46 46),(R u4 Z148 4)⟩,⟨Z1158,(R (R Z4744 u78 78) u79 79),Z1158,Z1158⟩,⟨Z2070,Z5231,Z2070,Z2070⟩,⟨(R u121 Z2930 121),Z5842,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4126 u86 86),Z7190,(R u4 Z341 4)⟩,⟨(R Z1367 u31 31),(R Z4883 u78 78),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2259,(R (R Z5392 u45 45) u109 109),Z2259,Z2259⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6218 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4316 u91 91),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1736,(R (R (R Z4994 u45 45) u79 79) u109 109),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5531,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3456,Z6510,Z3456,Z3456⟩⟩,⟨⟨Z882,(R Z4567 u106 106),(R (R Z7666 u64 64) u128 128),Z882⟩,⟨Z1959,(R (R Z5090 u86 86) u91 91),Z1959,Z1959⟩,⟨(R u117 Z2752 117),(R Z5715 u106 106),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3677,(R (R Z6805 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3885,(R Z7058 u30 30),(R u68 Z168 68)⟩,⟨(R u96 Z1216 96),(R Z4787 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2123 121),(R Z5273 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),Z5958,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4187 u86 86),(R Z7238 u30 30),(R u68 Z379 68)⟩,⟨(R Z1444 u91 91),(R (R Z4905 u79 79) u86 86),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2292 u106 106),Z5414,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3205 u128 128),(R (R Z6289 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4358 u91 91),(R Z7445 u30 30),(R Z621 u45 45)⟩,⟨Z1813,(R (R Z5015 u79 79) u106 106),Z1813,Z1813⟩,⟨Z2634,Z5555,Z2634,Z2634⟩,⟨Z3527,(R (R Z6626 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R Z964 u91 91),Z4614,(R (R (R Z7729 u46 46) u64 64) u128 128),(R Z964 u91 91)⟩,⟨Z1977,(R (R (R Z5140 u45 45) u86 86) u109 109),Z1977,Z1977⟩,⟨(R u117 Z2785 117),(R (R (R Z5764 u45 45) u106 106) u109 109),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3726,(R (R Z6868 u64 64) u128 128),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3792,(R Z6914 u47 47),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),Z4659,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 Z1010 68)⟩,⟨Z2025,(R Z5177 u86 86),Z2025,Z2025⟩,⟨(R u117 Z2846 117),Z5803,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z228,(R (R (R Z4018 u45 45) u78 78) u109 109),(R Z7118 u30 30),Z228⟩,⟨Z1296,(R (R (R Z4841 u45 45) u78 78) u109 109),Z1296,Z1296⟩,⟨(R Z2215 u47 47),Z5328,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3003 57),(R Z6062 u30 30),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z464,Z4246,(R Z7297 u30 30),Z464⟩,⟨(R u95 Z1594 95),(R Z4936 u79 79),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2472,(R Z5475 u91 91),Z2472,Z2472⟩,⟨Z3337,(R Z6362 u30 30),Z3337,Z3337⟩⟩,⟨⟨(R (R Z729 u31 31) u47 47),Z4470,(R Z7512 u30 30),(R (R Z729 u31 31) u47 47)⟩,⟨(R u68 Z1859 68),(R Z5040 u79 79),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2681,Z5657,Z2681,Z2681⟩,⟨Z3574,(R (R (R Z6706 u47 47) u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3830,Z6948,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1100 u30 30),Z4717,(R (R (R Z7848 u64 64) u116 116) u128 128),(R Z1100 u30 30)⟩,⟨Z2052,(R Z5210 u91 91),Z2052,Z2052⟩,⟨(R (R Z2911 u116 116) u128 128),(R (R Z5828 u45 45) u109 109),(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨Z303,(R Z4074 u79 79),(R (R Z7166 u64 64) u128 128),Z303⟩,⟨Z1335,(R (R (R Z4868 u45 45) u78 78) u109 109),Z1335,Z1335⟩,⟨Z2239,(R (R (R Z5374 u45 45) u106 106) u109 109),Z2239,Z2239⟩,⟨(R Z3074 u64 64),(R Z6154 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z546,Z4289,(R (R Z7358 u30 30) u46 46),Z546⟩,⟨(R u65 Z1694 65),(R (R Z4964 u79 79) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2501 u128 128),(R Z5500 u91 91),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3413,Z6462,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),Z4530,(R (R Z7622 u64 64) u128 128),(R u1 Z814 1)⟩,⟨Z1931,(R Z5061 u86 86),Z1931,Z1931⟩,⟨(R u117 Z2738 117),Z5689,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3633,(R Z6769 u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3873,(R (R Z7015 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1165,(R (R Z4749 u78 78) u79 79),Z1165,Z1165⟩,⟨Z2076,Z5247,Z2076,Z2076⟩,⟨(R u121 Z2934 121),Z5858,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4142 u86 86),(R Z7198 u46 46),(R u4 Z351 4)⟩,⟨Z1403,(R Z4891 u78 78),Z1403,Z1403⟩,⟨Z2267,(R (R Z5396 u45 45) u109 109),Z2267,Z2267⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6234,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4326 u91 91),(R (R Z7410 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R Z1762 u106 106),(R Z4999 u79 79),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2576,Z5538,Z2576,Z2576⟩,⟨Z3469,(R (R Z6530 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R Z911 u86 86),(R Z4579 u106 106),(R (R Z7681 u64 64) u128 128),(R Z911 u86 86)⟩,⟨Z1965,(R Z5103 u86 86),Z1965,Z1965⟩,⟨(R u53 Z2756 53),(R (R Z5728 u45 45) u109 109),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3691,Z6823,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3934 u106 106),(R (R Z7067 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R Z1231 u86 86),(R Z4793 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2140,(R (R Z5285 u45 45) u109 109),Z2140,Z2140⟩,⟨(R u57 Z2951 57),Z5974,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4197,(R Z7246 u116 116),(R u1 Z392 1)⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R (R (R Z4913 u45 45) u79 79) u86 86) u109 109),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5425 u91 91),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3209,Z6298,Z3209,Z3209⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4374,Z7462,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1817,(R (R Z5019 u79 79) u106 106),Z1817,Z1817⟩,⟨Z2659,(R (R Z5560 u45 45) u109 109),Z2659,Z2659⟩,⟨Z3534,(R (R Z6650 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4625 u45 45) u109 109),(R (R (R Z7747 u30 30) u64 64) u128 128),(R Z969 u91 91)⟩,⟨(R Z1998 u47 47),(R (R Z5151 u86 86) u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2808 53),(R Z5770 u106 106),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3756,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R Z6898 u47 47),(R u1 Z8 1)⟩,⟨(R u4 Z980 4),(R (R Z4634 u45 45) u109 109),(R (R Z7759 u30 30) u46 46),(R u4 Z980 4)⟩,⟨Z2008,(R Z5160 u86 86),Z2008,Z2008⟩,⟨(R u53 Z2819 53),(R Z5781 u106 106),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3984 u78 78),(R Z7079 u47 47),(R u1 Z180 1)⟩,⟨(R u57 Z1250 57),(R (R Z4809 u78 78) u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2159 u46 46),(R (R Z5290 u45 45) u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2956 57),Z6010,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4214 u106 106),(R (R Z7277 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1481,(R Z4921 u79 79),Z1481,Z1481⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5450 u91 91),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),Z6322,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z654,(R (R Z4390 u45 45) u109 109),(R (R Z7478 u64 64) u128 128),Z654⟩,⟨(R u4 Z1828 4),(R Z5025 u79 79),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2667,(R (R Z5565 u45 45) u109 109),Z2667,Z2667⟩,⟨Z3542,(R (R Z6669 u64 64) u128 128),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,(R Z6928 u46 46),(R u65 Z29 65)⟩,⟨(R u53 Z1041 53),Z4683,(R (R Z7826 u64 64) u128 128),(R u53 Z1041 53)⟩,⟨Z2030,(R Z5192 u86 86),Z2030,Z2030⟩,⟨(R Z2880 u64 64),Z5816,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z250,(R Z4034 u78 78),(R (R Z7133 u30 30) u46 46),Z250⟩,⟨(R Z1314 u30 30),(R Z4848 u78 78),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2222,Z5333,Z2222,Z2222⟩,⟨(R u57 Z3014 57),(R (R Z6098 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4266,(R (R Z7306 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z4948 u79 79),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R (R Z5482 u45 45) u91 91) u109 109),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3353,(R (R Z6398 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z760,(R (R Z4482 u45 45) u109 109),(R (R Z7545 u64 64) u128 128),Z760⟩,⟨(R u53 Z1881 53),(R Z5045 u79 79),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2721 53),(R (R Z5672 u45 45) u109 109),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3585,Z6719,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3840,(R Z6961 u30 30),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1141,(R (R (R Z4736 u78 78) u79 79) u91 91),Z1141,Z1141⟩,⟨Z2059,Z5223,Z2059,Z2059⟩,⟨(R u57 Z2920 57),(R (R Z5833 u45 45) u109 109),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z330,(R (R (R Z4091 u45 45) u79 79) u109 109),(R (R (R Z7172 u64 64) u116 116) u128 128),Z330⟩,⟨Z1340,(R (R (R Z4876 u45 45) u78 78) u109 109),Z1340,Z1340⟩,⟨Z2245,Z5384,Z2245,Z2245⟩,⟨Z3094,Z6170,Z3094,Z3094⟩⟩,⟨⟨(R u4 Z557 4),Z4302,(R Z7384 u46 46),(R u4 Z557 4)⟩,⟨Z1718,(R Z4970 u79 79),Z1718,Z1718⟩,⟨(R Z2506 u128 128),Z5521,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3424,(R Z6486 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),(R Z4554 u106 106),Z7635,(R u65 Z845 65)⟩,⟨Z1947,(R Z5074 u86 86),Z1947,Z1947⟩,⟨(R u117 Z2743 117),Z5700,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3644,Z6781,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3878,(R (R Z7034 u47 47) u116 116),(R u68 Z161 68)⟩,⟨Z1178,(R (R Z4759 u78 78) u86 86),Z1178,Z1178⟩,⟨Z2081,Z5254,Z2081,Z2081⟩,⟨(R u121 Z2939 121),Z5864,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4166 u86 86),(R Z7217 u30 30),(R u68 Z366 68)⟩,⟨(R Z1419 u32 32),(R Z4897 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2276,Z5405,Z2276,Z2276⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z6266,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z595,(R (R (R Z4338 u45 45) u91 91) u109 109),Z7429,Z595⟩,⟨Z1782,(R (R (R Z5004 u45 45) u79 79) u109 109),Z1782,Z1782⟩,⟨(R Z2607 u116 116),(R Z5544 u106 106),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3486,(R (R (R Z6566 u30 30) u64 64) u128 128),Z3486,Z3486⟩⟩,⟨⟨Z917,(R (R Z4589 u45 45) u109 109),(R Z7692 u30 30),Z917⟩,⟨Z1970,(R Z5113 u86 86),Z1970,Z1970⟩,⟨(R u53 Z2761 53),(R (R (R Z5753 u45 45) u106 106) u109 109),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3710,(R (R Z6844 u30 30) u46 46),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,Z6905,(R u1 Z14 1)⟩,⟨(R u4 Z987 4),(R (R Z4641 u45 45) u109 109),(R (R (R (R Z7767 u30 30) u47 47) u64 64) u128 128),(R u4 Z987 4)⟩,⟨Z2012,(R (R (R Z5167 u45 45) u86 86) u109 109),Z2012,Z2012⟩,⟨(R u117 Z2833 117),(R (R Z5790 u45 45) u109 109),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z3990 u78 78) u91 91),Z7090,(R u65 Z207 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z4818 u45 45) u78 78) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z5306,Z2189,Z2189⟩,⟨(R u121 Z2977 121),(R (R Z6026 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4223 u45 45) u109 109),(R (R Z7286 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R u96 Z1530 96),(R (R Z4927 u79 79) u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2444,(R Z5458 u91 91),Z2444,Z2444⟩,⟨(R Z3258 u128 128),(R Z6342 u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4398,(R (R (R Z7487 u47 47) u64 64) u128 128),(R (R Z676 u30 30) u46 46)⟩,⟨(R u4 Z1836 4),(R (R (R Z5030 u45 45) u79 79) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2671,Z5574,Z2671,Z2671⟩,⟨Z3550,(R Z6682 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,Z6935,(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),Z4691,(R Z7835 u116 116),(R u117 Z1069 117)⟩,⟨Z2039,(R Z5198 u106 106),Z2039,Z2039⟩,⟨Z2895,(R (R Z5821 u45 45) u109 109),Z2895,Z2895⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4046 u78 78),Z7147,(R (R Z275 u78 78) u86 86)⟩,⟨Z1320,(R (R Z4859 u78 78) u106 106),Z1320,Z1320⟩,⟨Z2228,Z5339,Z2228,Z2228⟩,⟨(R u121 Z3028 121),Z6110,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z514,(R Z4274 u106 106),(R Z7339 u46 46),Z514⟩,⟨(R u96 Z1644 96),(R (R Z4954 u79 79) u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2485,(R (R (R Z5486 u45 45) u91 91) u109 109),Z2485,Z2485⟩,⟨Z3373,Z6418,Z3373,Z3373⟩⟩,⟨⟨(R Z779 u32 32),Z4509,(R Z7576 u116 116),(R Z779 u32 32)⟩,⟨(R u117 Z1903 117),(R Z5052 u79 79),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2726 53),(R (R Z5680 u45 45) u109 109),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3593,(R Z6738 u30 30),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3859,(R Z6979 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1155 u31 31),(R (R (R Z4741 u78 78) u79 79) u106 106),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2066,(R (R Z5227 u45 45) u109 109),Z2066,Z2066⟩,⟨(R u57 Z2927 57),(R (R Z5837 u45 45) u109 109),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4118 u79 79),Z7183,(R u4 Z335 4)⟩,⟨Z1355,(R (R (R Z4880 u45 45) u78 78) u109 109),Z1355,Z1355⟩,⟨Z2254,Z5389,Z2254,Z2254⟩,⟨(R Z3102 u116 116),Z6206,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u4 Z564 4),Z4310,(R (R Z7391 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1729,(R Z4976 u79 79),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5528,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3441,(R (R Z6492 u64 64) u128 128),Z3441,Z3441⟩⟩,⟨⟨Z871,(R Z4562 u106 106),(R (R Z7650 u30 30) u116 116),Z871⟩,⟨Z1952,(R Z5081 u86 86),Z1952,Z1952⟩,⟨(R u117 Z2748 117),Z5707,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3671,(R Z6789 u46 46),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3882,Z7042,(R u68 Z165 68)⟩,⟨(R Z1207 u32 32),(R (R Z4766 u78 78) u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2091 57),Z5267,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2943 121),Z5869,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4182 u86 86),Z7227,(R u68 Z373 68)⟩,⟨(R u96 Z1433 96),(R Z4902 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2289 u106 106),Z5410,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3201,Z6274,Z3201,Z3201⟩⟩,⟨⟨Z611,(R Z4350 u91 91),Z7439,Z611⟩,⟨Z1790,(R (R Z5012 u79 79) u106 106),Z1790,Z1790⟩,⟨Z2611,(R Z5550 u106 106),Z2611,Z2611⟩,⟨Z3501,(R Z6622 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z935,Z4605,(R (R Z7717 u64 64) u128 128),Z935⟩,⟨Z1974,(R Z5133 u86 86),Z1974,Z1974⟩,⟨(R u117 Z2781 117),(R (R (R Z5761 u45 45) u106 106) u109 109),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3722,Z6857,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,Z6911,(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R (R Z4646 u45 45) u109 109),Z7803,(R u68 Z1002 68)⟩,⟨Z2021,(R (R (R Z5171 u45 45) u86 86) u109 109),Z2021,Z2021⟩,⟨(R u117 Z2843 117),(R (R Z5794 u45 45) u109 109),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4010 u78 78) u106 106),(R Z7108 u30 30),(R u65 Z214 65)⟩,⟨Z1288,(R Z4825 u78 78),Z1288,Z1288⟩,⟨(R Z2212 u47 47),(R Z5315 u91 91),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3000 57),Z6042,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z459,Z4237,(R (R (R Z7292 u64 64) u116 116) u128 128),Z459⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z4933 u79 79),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R Z2452 u79 79),(R (R Z5466 u91 91) u106 106),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3331,Z6350,Z3331,Z3331⟩⟩,⟨⟨Z707,Z4414,(R (R Z7500 u64 64) u128 128),Z707⟩,⟨(R u68 Z1851 68),(R (R (R Z5034 u45 45) u79 79) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2678,Z5584,Z2678,Z2678⟩,⟨Z3568,(R (R (R Z6697 u46 46) u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3827,(R Z6943 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,Z4706,(R (R Z7844 u46 46) u116 116),Z1088⟩,⟨Z2046,Z5202,Z2046,Z2046⟩,⟨(R Z2908 u116 116),(R (R Z5825 u45 45) u109 109),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z281,(R (R Z4064 u79 79) u91 91),(R Z7159 u46 46),Z281⟩,⟨Z1328,(R (R Z4865 u78 78) u106 106),Z1328,Z1328⟩,⟨Z2236,Z5362,Z2236,Z2236⟩,⟨Z3052,Z6142,Z3052,Z3052⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4282 u45 45) u109 109),(R (R Z7352 u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1659,(R (R Z4960 u79 79) u91 91),Z1659,Z1659⟩,⟨Z2493,(R Z5492 u91 91),Z2493,Z2493⟩,⟨Z3384,(R (R Z6445 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4521 u45 45) u109 109),(R (R Z7593 u30 30) u46 46),(R u96 Z803 96)⟩,⟨(R Z1919 u109 109),(R Z5056 u79 79),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2735 53),(R (R Z5684 u45 45) u109 109),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3613,(R (R Z6747 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3864,(R (R Z6998 u30 30) u47 47),(R u4 Z149 4)⟩,⟨(R u95 Z1160 95),(R (R Z4746 u78 78) u79 79),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z2071,Z5232,Z2071,Z2071⟩,⟨(R u121 Z2931 121),Z5843,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4129 u86 86) u91 91),Z7191,(R u4 Z345 4)⟩,⟨Z1394,(R Z4885 u78 78),Z1394,Z1394⟩,⟨Z2261,(R (R Z5393 u45 45) u109 109),Z2261,Z2261⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6226 u116 116),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4322 u91 91),(R (R (R Z7397 u64 64) u116 116) u128 128),(R u68 Z580 68)⟩,⟨Z1750,(R Z4996 u79 79),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5532 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3458,Z6514,Z3458,Z3458⟩⟩,⟨⟨Z885,(R Z4570 u106 106),(R (R Z7672 u64 64) u128 128),Z885⟩,⟨Z1961,(R (R Z5093 u86 86) u91 91),Z1961,Z1961⟩,⟨Z2753,(R (R Z5725 u45 45) u109 109),Z2753,Z2753⟩,⟨Z3684,(R Z6808 u30 30),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3886,Z7063,(R u68 Z169 68)⟩,⟨(R u96 Z1217 96),(R Z4790 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2125 121),(R Z5275 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2948 57),Z5962,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z384,Z4190,Z7242,Z384⟩,⟨Z1447,(R (R (R Z4906 u79 79) u86 86) u91 91),Z1447,Z1447⟩,⟨Z2293,Z5417,Z2293,Z2293⟩,⟨(R Z3206 u128 128),(R (R Z6290 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4362 u91 91),(R (R Z7449 u30 30) u46 46),(R Z625 u45 45)⟩,⟨Z1814,(R (R Z5016 u79 79) u106 106),Z1814,Z1814⟩,⟨Z2635,Z5557,Z2635,Z2635⟩,⟨Z3530,Z6630,Z3530,Z3530⟩⟩,⟨⟨Z966,Z4615,(R (R (R Z7731 u47 47) u64 64) u128 128),Z966⟩,⟨Z1978,(R Z5144 u86 86),Z1978,Z1978⟩,⟨(R u117 Z2787 117),(R (R (R Z5765 u45 45) u106 106) u109 109),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3727,(R (R Z6873 u64 64) u128 128),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R (R Z6916 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),Z4674,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u68 Z1013 68)⟩,⟨Z2026,(R Z5183 u86 86),Z2026,Z2026⟩,⟨(R u117 Z2847 117),Z5807,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z237,(R (R (R Z4019 u45 45) u78 78) u109 109),Z7123,Z237⟩,⟨Z1302,(R Z4842 u78 78),Z1302,Z1302⟩,⟨Z2216,Z5329,Z2216,Z2216⟩,⟨(R u57 Z3010 57),Z6078,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z469,Z4249,Z7301,Z469⟩,⟨(R u95 (R (R Z1605 u79 79) u91 91) 95),(R (R Z4937 u79 79) u91 91),(R u95 (R (R Z1605 u79 79) u91 91) 95),(R u95 (R (R Z1605 u79 79) u91 91) 95)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5476 u91 91),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3339,Z6374,Z3339,Z3339⟩⟩,⟨⟨(R (R Z730 u31 31) u47 47),(R Z4473 u106 106),Z7514,(R (R Z730 u31 31) u47 47)⟩,⟨(R u68 Z1862 68),(R Z5041 u79 79),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2683,Z5659,Z2683,Z2683⟩,⟨Z3575,(R (R (R Z6708 u47 47) u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3833,(R Z6949 u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1101 u30 30),Z4718,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R Z1101 u30 30)⟩,⟨Z2053,(R (R (R Z5214 u45 45) u91 91) u109 109),Z2053,Z2053⟩,⟨(R u57 Z2914 57),(R (R Z5829 u45 45) u109 109),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z304,(R (R Z4082 u79 79) u106 106),(R (R Z7167 u46 46) u47 47),Z304⟩,⟨Z1336,(R Z4871 u78 78),Z1336,Z1336⟩,⟨Z2240,(R Z5376 u106 106),Z2240,Z2240⟩,⟨(R Z3075 u64 64),(R Z6162 u116 116),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4290,(R (R Z7359 u30 30) u47 47),(R u4 Z548 4)⟩,⟨(R u65 Z1698 65),(R (R Z4965 u79 79) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2502,(R Z5502 u91 91),Z2502,Z2502⟩,⟨Z3415,Z6466,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z819 1),Z4537,(R (R Z7626 u64 64) u128 128),(R u1 Z819 1)⟩,⟨Z1937,(R (R Z5063 u86 86) u106 106),Z1937,Z1937⟩,⟨(R u117 Z2739 117),Z5693,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3635,Z6774,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3874,(R (R Z7021 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u95 Z1166 95),(R (R Z4750 u78 78) u79 79),(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨Z2077,(R Z5248 u106 106),Z2077,Z2077⟩,⟨(R u121 Z2935 121),Z5859,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4150 u86 86) u106 106),(R Z7199 u47 47),(R u4 Z352 4)⟩,⟨Z1404,(R Z4893 u78 78),Z1404,Z1404⟩,⟨Z2268,Z5397,Z2268,Z2268⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6238,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4328 u91 91),Z7418,(R u68 Z587 68)⟩,⟨(R Z1763 u106 106),(R Z5000 u79 79),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2581,Z5539,Z2581,Z2581⟩,⟨Z3470,(R Z6542 u30 30),Z3470,Z3470⟩⟩,⟨⟨(R Z913 u86 86),(R Z4581 u106 106),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z913 u86 86)⟩,⟨Z1966,(R Z5106 u86 86),Z1966,Z1966⟩,⟨(R u53 Z2757 53),(R (R Z5729 u45 45) u109 109),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3692,(R (R Z6828 u64 64) u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3970,Z7071,(R u68 Z173 68)⟩,⟨Z1235,(R Z4798 u78 78),Z1235,Z1235⟩,⟨Z2145,(R (R Z5286 u45 45) u109 109),Z2145,Z2145⟩,⟨(R u57 Z2952 57),Z5986,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4198,(R (R Z7247 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R Z1472 u30 30),(R (R Z4917 u79 79) u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z5443 u91 91),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3211,Z6302,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4382 u106 106),Z7463,(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1818,(R (R Z5020 u79 79) u106 106),Z1818,Z1818⟩,⟨(R Z2660 u116 116),(R (R Z5561 u45 45) u109 109),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3536,Z6654,Z3536,Z3536⟩⟩,⟨⟨Z970,(R (R Z4626 u45 45) u109 109),(R (R Z7750 u30 30) u46 46),Z970⟩,⟨(R Z2001 u47 47),(R (R Z5153 u86 86) u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2809 53),(R Z5773 u106 106),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3758,(R (R (R Z6883 u64 64) u116 116) u128 128),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3775,(R Z6899 u116 116),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),(R (R Z4635 u45 45) u109 109),(R (R (R Z7762 u30 30) u64 64) u128 128),(R u4 Z982 4)⟩,⟨Z2009,(R Z5161 u86 86),Z2009,Z2009⟩,⟨(R u53 Z2820 53),(R Z5783 u106 106),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z3985 u78 78),(R (R Z7081 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u57 Z1251 57),(R (R Z4810 u78 78) u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2160,(R (R Z5291 u45 45) u109 109),Z2160,Z2160⟩,⟨(R u121 Z2973 121),(R Z6014 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4217,(R Z7279 u46 46),(R u65 Z424 65)⟩,⟨(R u95 Z1487 95),(R (R Z4922 u79 79) u91 91),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2432,(R Z5452 u91 91),Z2432,Z2432⟩,⟨(R (R Z3237 u31 31) u47 47),Z6326,(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨Z657,Z4393,(R (R Z7482 u64 64) u128 128),Z657⟩,⟨(R u4 Z1831 4),(R Z5026 u79 79),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,Z5568,Z2668,Z2668⟩,⟨Z3543,(R (R Z6670 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R (R Z6931 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u53 Z1043 53),Z4686,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u53 Z1043 53)⟩,⟨Z2032,Z5194,Z2032,Z2032⟩,⟨(R Z2881 u64 64),(R (R Z5817 u45 45) u109 109),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z251,(R Z4038 u78 78),(R (R Z7134 u30 30) u47 47),Z251⟩,⟨Z1316,(R (R (R Z4851 u45 45) u78 78) u109 109),Z1316,Z1316⟩,⟨Z2224,Z5336,Z2224,Z2224⟩,⟨(R u57 Z3015 57),(R (R Z6100 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4269,(R Z7310 u30 30),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z4950 u79 79),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2481,(R (R (R Z5483 u45 45) u91 91) u109 109),Z2481,Z2481⟩,⟨Z3355,Z6402,Z3355,Z3355⟩⟩,⟨⟨Z762,Z4498,(R (R Z7560 u64 64) u128 128),Z762⟩,⟨(R u53 Z1883 53),(R Z5046 u79 79),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2722 53),Z5674,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3586,Z6726,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3841,(R (R Z6970 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1151 u31 31),(R (R Z4737 u78 78) u79 79),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2062,Z5224,Z2062,Z2062⟩,⟨(R u57 Z2921 57),(R (R Z5834 u45 45) u109 109),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z332 u79 79),(R (R (R Z4092 u45 45) u79 79) u109 109),Z7176,(R Z332 u79 79)⟩,⟨Z1343,(R (R (R Z4877 u45 45) u78 78) u109 109),Z1343,Z1343⟩,⟨Z2247,Z5385,Z2247,Z2247⟩,⟨(R (R Z3099 u116 116) u128 128),Z6174,(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4303,(R Z7385 u47 47),(R u4 Z560 4)⟩,⟨Z1720,(R (R (R Z4971 u45 45) u79 79) u109 109),Z1720,Z1720⟩,⟨Z2507,(R (R Z5524 u45 45) u109 109),Z2507,Z2507⟩,⟨Z3425,(R (R Z6489 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4557 u45 45) u106 106) u109 109),(R (R Z7642 u64 64) u128 128),(R u65 Z849 65)⟩,⟨(R Z1948 u46 46),(R Z5077 u86 86),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2744 117),Z5701,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3645,(R Z6783 u30 30),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3879,(R (R (R Z7035 u47 47) u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1182,(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109),Z1182,Z1182⟩,⟨Z2082,Z5256,Z2082,Z2082⟩,⟨(R u121 Z2940 121),Z5865,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4170 u86 86),Z7220,(R u68 Z367 68)⟩,⟨(R Z1420 u32 32),(R Z4898 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2278,Z5407,Z2278,Z2278⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z6269,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z599,(R Z4344 u91 91),(R Z7430 u46 46),Z599⟩,⟨Z1787,(R Z5007 u79 79),Z1787,Z1787⟩,⟨(R Z2608 u116 116),(R Z5545 u106 106),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3491,(R (R (R Z6568 u30 30) u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z922,(R (R Z4590 u45 45) u109 109),(R (R Z7693 u30 30) u46 46),Z922⟩,⟨Z1971,(R (R (R Z5130 u45 45) u86 86) u109 109),Z1971,Z1971⟩,⟨(R u53 Z2762 53),(R Z5757 u106 106),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3713,(R (R Z6845 u30 30) u47 47),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,Z6906,(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R (R Z4642 u45 45) u109 109),(R (R (R (R Z7768 u30 30) u64 64) u116 116) u128 128),(R u4 Z989 4)⟩,⟨Z2013,(R (R (R Z5168 u45 45) u86 86) u109 109),Z2013,Z2013⟩,⟨(R u117 Z2834 117),(R (R Z5791 u45 45) u109 109),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3994 u78 78),(R Z7091 u46 46),(R u65 Z208 65)⟩,⟨(R u121 Z1279 121),(R Z4822 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2191,Z5309,Z2191,Z2191⟩,⟨(R u121 Z2979 121),Z6030,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4229,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1533,(R Z4928 u79 79),Z1533,Z1533⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5462 u91 91),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3317,(R (R Z6345 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4402,(R (R (R Z7488 u64 64) u116 116) u128 128),(R (R Z677 u30 30) u46 46)⟩,⟨(R u4 Z1837 4),(R (R (R Z5031 u45 45) u79 79) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2672,Z5576,Z2672,Z2672⟩,⟨Z3563,(R (R Z6685 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,Z6940,(R u65 Z34 65)⟩,⟨(R Z1070 u86 86),Z4692,(R (R (R Z7839 u46 46) u64 64) u128 128),(R Z1070 u86 86)⟩,⟨Z2040,Z5199,Z2040,Z2040⟩,⟨Z2901,(R (R Z5822 u45 45) u109 109),Z2901,Z2901⟩⟩,⟨⟨(R Z277 u86 86),(R Z4056 u79 79),(R Z7148 u46 46),(R Z277 u86 86)⟩,⟨Z1322,(R (R (R (R Z4860 u45 45) u78 78) u106 106) u109 109),Z1322,Z1322⟩,⟨Z2232,(R (R Z5355 u45 45) u109 109),Z2232,Z2232⟩,⟨(R u121 Z3036 121),Z6122,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z515,Z4277,(R Z7340 u47 47),Z515⟩,⟨(R u96 Z1646 96),(R (R Z4955 u79 79) u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2487,(R (R (R Z5487 u45 45) u91 91) u109 109),Z2487,Z2487⟩,⟨Z3375,Z6422,Z3375,Z3375⟩⟩,⟨⟨Z780,Z4510,(R (R Z7577 u64 64) u128 128),Z780⟩,⟨(R u117 Z1907 117),(R Z5053 u79 79),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2728 53),(R (R Z5681 u45 45) u109 109),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3594,Z6743,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3860,(R (R Z6981 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1156,(R (R Z4742 u78 78) u79 79),Z1156,Z1156⟩,⟨Z2067,Z5228,Z2067,Z2067⟩,⟨(R u57 Z2928 57),Z5838,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4122 u86 86),(R Z7184 u46 46),(R u4 Z339 4)⟩,⟨(R Z1363 u31 31),(R (R (R Z4881 u45 45) u78 78) u109 109),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2255,(R (R Z5390 u45 45) u109 109),Z2255,Z2255⟩,⟨(R (R Z3103 u116 116) u128 128),Z6210,(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4311,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1734,(R Z4977 u79 79),Z1734,Z1734⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5529,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3443,(R Z6494 u30 30),Z3443,Z3443⟩⟩,⟨⟨Z873,(R Z4565 u106 106),(R (R (R Z7651 u30 30) u64 64) u128 128),Z873⟩,⟨Z1954,(R Z5084 u86 86),Z1954,Z1954⟩,⟨(R u117 Z2750 117),(R (R (R Z5709 u45 45) u106 106) u109 109),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3674,(R (R Z6792 u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3883,(R Z7043 u30 30),(R u68 Z166 68)⟩,⟨(R Z1208 u32 32),(R (R Z4767 u78 78) u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2093 57),(R (R (R Z5269 u45 45) u106 106) u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2945 121),Z5871,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4185 u86 86),(R Z7235 u47 47),(R u68 Z377 68)⟩,⟨(R u96 Z1438 96),(R Z4903 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2290 u106 106),Z5411,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3203,(R Z6278 u46 46),Z3203,Z3203⟩⟩,⟨⟨Z613,(R Z4354 u91 91),(R Z7441 u47 47),Z613⟩,⟨Z1805,(R (R (R (R Z5013 u45 45) u79 79) u106 106) u109 109),Z1805,Z1805⟩,⟨Z2613,(R (R Z5551 u45 45) u109 109),Z2613,Z2613⟩,⟨Z3503,(R Z6623 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z938,Z4606,(R (R Z7722 u64 64) u128 128),Z938⟩,⟨Z1975,(R Z5134 u86 86),Z1975,Z1975⟩,⟨(R u117 Z2782 117),(R (R (R Z5762 u45 45) u106 106) u109 109),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3724,(R Z6859 u46 46),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,Z6912,(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),(R (R Z4647 u45 45) u109 109),(R Z7806 u116 116),(R u68 Z1004 68)⟩,⟨Z2023,(R Z5172 u86 86),Z2023,Z2023⟩,⟨(R u117 Z2844 117),(R (R Z5795 u45 45) u109 109),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4014 u78 78),(R Z7114 u46 46),(R u65 Z218 65)⟩,⟨Z1290,(R Z4838 u78 78),Z1290,Z1290⟩,⟨Z2213,(R (R (R Z5319 u45 45) u91 91) u109 109),Z2213,Z2213⟩,⟨(R u57 Z3001 57),Z6046,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z461,Z4238,Z7295,Z461⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z4934 u79 79),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z5471 u91 91) u106 106),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3333,Z6354,Z3333,Z3333⟩⟩,⟨⟨Z710,Z4417,Z7501,Z710⟩,⟨(R u68 Z1853 68),(R (R (R Z5035 u45 45) u79 79) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2679,Z5585,Z2679,Z2679⟩,⟨Z3569,(R (R (R Z6698 u46 46) u64 64) u128 128),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3828,(R (R Z6945 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1098 u30 30),Z4707,(R (R (R Z7845 u46 46) u64 64) u128 128),(R Z1098 u30 30)⟩,⟨Z2047,Z5203,Z2047,Z2047⟩,⟨(R Z2909 u128 128),(R (R Z5826 u45 45) u109 109),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z301,(R Z4066 u79 79),(R (R Z7162 u64 64) u128 128),Z301⟩,⟨Z1329,(R (R Z4866 u78 78) u106 106),Z1329,Z1329⟩,⟨Z2237,(R (R Z5365 u45 45) u109 109),Z2237,Z2237⟩,⟨Z3072,Z6146,Z3072,Z3072⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4283 u45 45) u109 109),(R Z7354 u30 30),(R (R Z544 u79 79) u91 91)⟩,⟨(R u1 Z1663 1),(R (R Z4961 u79 79) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2495,(R Z5496 u91 91),Z2495,Z2495⟩,⟨Z3385,(R (R Z6446 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4522 u45 45) u109 109),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u96 Z804 96)⟩,⟨Z1924,(R Z5057 u86 86),Z1924,Z1924⟩,⟨(R u53 Z2736 53),(R (R Z5685 u45 45) u109 109),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3620,Z6759,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3866,(R (R (R Z7000 u30 30) u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1161,(R (R Z4747 u78 78) u79 79),Z1161,Z1161⟩,⟨Z2072,Z5233,Z2072,Z2072⟩,⟨(R u121 Z2932 121),Z5855,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4130 u86 86) u91 91),Z7196,(R u4 Z346 4)⟩,⟨Z1396,(R Z4889 u78 78),Z1396,Z1396⟩,⟨Z2264,(R (R Z5394 u45 45) u109 109),Z2264,Z2264⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6229 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4324 u91 91),Z7398,(R u68 Z581 68)⟩,⟨(R Z1760 u106 106),(R Z4997 u79 79),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5534 u45 45) u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3462,(R Z6526 u116 116),Z3462,Z3462⟩⟩,⟨⟨Z887,(R Z4574 u106 106),(R Z7674 u46 46),Z887⟩,⟨Z1963,(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),Z1963,Z1963⟩,⟨(R u53 Z2754 53),(R (R Z5726 u45 45) u109 109),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3686,(R (R Z6817 u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3914 u91 91),(R Z7064 u46 46),(R u68 Z170 68)⟩,⟨(R u96 Z1226 96),(R (R (R Z4791 u45 45) u78 78) u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5277 u45 45) u109 109),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2949 57),Z5966,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z387,(R Z4193 u91 91),Z7243,Z387⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z4907 u79 79) u86 86),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R Z2294 u106 106),(R Z5419 u91 91),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3207 u128 128),(R (R Z6292 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4363 u91 91),(R (R Z7450 u30 30) u47 47),(R (R Z646 u78 78) u79 79)⟩,⟨Z1815,(R (R Z5017 u79 79) u106 106),Z1815,Z1815⟩,⟨Z2639,Z5558,Z2639,Z2639⟩,⟨Z3531,Z6634,Z3531,Z3531⟩⟩,⟨⟨(R Z967 u91 91),Z4619,(R (R Z7744 u30 30) u46 46),(R Z967 u91 91)⟩,⟨Z1984,(R Z5147 u86 86),Z1984,Z1984⟩,⟨Z2806,(R (R (R Z5766 u45 45) u106 106) u109 109),Z2806,Z2806⟩,⟨Z3729,(R (R Z6877 u64 64) u128 128),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,Z6920,(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),Z4678,(R (R (R Z7817 u64 64) u116 116) u128 128),(R u53 Z1027 53)⟩,⟨Z2027,(R Z5184 u86 86),Z2027,Z2027⟩,⟨(R u117 Z2848 117),Z5808,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z243,(R Z4022 u78 78),(R (R Z7127 u64 64) u128 128),Z243⟩,⟨(R Z1310 u30 30),(R Z4843 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2219,(R Z5330 u106 106),Z2219,Z2219⟩,⟨(R u57 Z3011 57),Z6082,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4250,Z7302,(R Z487 u78 78)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z4938 u79 79),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R (R Z2476 u46 46) u47 47),(R Z5478 u91 91),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3341,Z6378,Z3341,Z3341⟩⟩,⟨⟨(R (R Z731 u31 31) u47 47),(R Z4474 u106 106),(R (R Z7527 u30 30) u46 46),(R (R Z731 u31 31) u47 47)⟩,⟨Z1871,(R Z5042 u79 79),Z1871,Z1871⟩,⟨Z2689,Z5662,Z2689,Z2689⟩,⟨Z3577,(R (R (R Z6710 u64 64) u116 116) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3835,Z6951,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1129,(R (R (R Z4733 u78 78) u79 79) u86 86),(R (R (R (R Z7851 u46 46) u64 64) u116 116) u128 128),Z1129⟩,⟨Z2055,(R Z5215 u91 91),Z2055,Z2055⟩,⟨(R u57 Z2916 57),(R (R Z5830 u45 45) u109 109),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z317,(R Z4085 u79 79),(R (R Z7168 u46 46) u116 116),Z317⟩,⟨Z1337,(R Z4872 u78 78),Z1337,Z1337⟩,⟨Z2241,(R Z5378 u106 106),Z2241,Z2241⟩,⟨Z3076,(R (R Z6165 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u4 Z551 4),Z4291,(R (R Z7360 u30 30) u116 116),(R u4 Z551 4)⟩,⟨(R u65 Z1700 65),(R Z4967 u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2503 u128 128),(R Z5504 u91 91),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3417,Z6470,Z3417,Z3417⟩⟩,⟨⟨Z833,Z4547,(R (R (R Z7629 u46 46) u64 64) u128 128),Z833⟩,⟨Z1940,(R (R (R Z5065 u45 45) u86 86) u109 109),Z1940,Z1940⟩,⟨(R u117 Z2740 117),Z5694,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3637,(R Z6775 u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3875,(R (R Z7026 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u95 Z1169 95),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2078,(R (R Z5250 u45 45) u109 109),Z2078,Z2078⟩,⟨(R u121 Z2936 121),Z5860,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4155 u86 86),(R (R Z7201 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1410,(R Z4894 u78 78),Z1410,Z1410⟩,⟨Z2273,Z5402,Z2273,Z2273⟩,⟨Z3158,Z6246,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4329 u91 91) u106 106),(R Z7421 u116 116),(R u68 Z589 68)⟩,⟨(R Z1764 u106 106),(R Z5001 u79 79),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2582,Z5540,Z2582,Z2582⟩,⟨Z3471,(R (R Z6554 u30 30) u46 46),Z3471,Z3471⟩⟩,⟨⟨Z914,(R Z4582 u106 106),(R (R (R Z7686 u47 47) u64 64) u128 128),Z914⟩,⟨Z1967,(R (R (R Z5107 u45 45) u86 86) u109 109),Z1967,Z1967⟩,⟨(R u53 Z2758 53),(R (R Z5730 u45 45) u109 109),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3696,Z6831,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z3977 u78 78) u86 86),(R Z7072 u30 30),(R u68 Z174 68)⟩,⟨(R u57 Z1239 57),(R (R Z4804 u78 78) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,(R (R Z5287 u45 45) u109 109),Z2151,Z2151⟩,⟨(R u57 Z2953 57),(R Z5990 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4200,(R (R Z7253 u30 30) u46 46),(R u65 Z415 65)⟩,⟨(R Z1473 u31 31),(R (R Z4918 u79 79) u86 86),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z5446 u45 45) u91 91) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6306,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4385,(R (R Z7467 u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨(R u4 Z1822 4),(R (R (R Z5021 u45 45) u79 79) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2661 u116 116),(R (R Z5562 u45 45) u109 109),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3538,(R Z6658 u46 46),Z3538,Z3538⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4629 u45 45) u109 109),(R (R (R Z7753 u30 30) u64 64) u128 128),(R u4 Z973 4)⟩,⟨(R Z2002 u47 47),(R (R Z5155 u86 86) u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2810 53),(R Z5775 u106 106),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3759,Z6886,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31707 ok31707)
