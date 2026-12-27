import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s19647 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12080021532) (lf 286725) (lf 286725)) (node (lf 26941189316623) (lf 1144026463994593356) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308434414017740820) (lf 140752253845564) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3416479)) (node (node (lf 24740957921293) (lf 139646433361948) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716906541208) (lf 720660612170072076) (lf 101716906541208) (lf 101716906541208)) (lf 14832836817) (lf 3162439)) (node (node (lf 954862087250813060) (lf 837765194913890350) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 17047216302) (lf 140752253517844) (lf 17047216302) (lf 17047216302)) (lf 7584194637) (lf 3473785)) (node (node (lf 810742502000967812) (lf 117661435084876) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5302231115) (lf 120958628397112) (lf 5302231115) (lf 5302231115)) (lf 8389566549) (lf 15436128358))) (node (node (node (lf 1597603) (lf 917532) (lf 1597603) (lf 1597603)) (node (lf 62125695688721) (lf 116555749474388) (lf 62125695688721) (lf 62125695688721)) (node (lf 48934106488855) (lf 1153049062452035672) (lf 48934106488855) (lf 48934106488855)) (lf 3326229)) (node (node (lf 783705509597364358) (lf 810742498443296812) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9224227824150620029098) (lf 1044956069225103372) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1892455) (lf 3490133)) (node (node (lf 12416393367) (lf 1035923578652753966) (lf 12416393367) (lf 12416393367)) (node (lf 14161600707) (lf 140752253534230) (lf 14161600707) (lf 14161600707)) (lf 8523735143) (lf 3539327)) (node (node (lf 3825541157) (lf 138552693194836) (lf 3825541157) (lf 3825541157)) (node (lf 112713566560397) (lf 17181671584) (lf 112713566560397) (lf 112713566560397)) (lf 17114783959) (lf 1135019265209892940))) (node (node (node (lf 1237127) (lf 1135019264605519900) (lf 1237127) (lf 1237127)) (node (lf 12550824083) (lf 126451354222682) (lf 12550824083) (lf 12550824083)) (lf 5973385241) (lf 3260711)) (node (node (lf 10805715085) (lf 9297996777246626889772) (lf 10805715085) (lf 10805715085)) (node (lf 4094074925) (lf 1153011674090078222) (lf 4094074925) (lf 4094074925)) (lf 7584161895) (lf 3318163)) (node (node (lf 12483518602) (lf 7527109350565335220276) (lf 12483518602) (lf 12483518602)) (node (lf 56630151012419) (lf 1153018271965249562) (lf 56630151012419) (lf 56630151012419)) (lf 62129454063665) (lf 954857684640038919)) (node (node (lf 3959791659) (lf 15435956326) (lf 3959791659) (lf 3959791659)) (node (lf 12322920481182758551566) (lf 1153022671488221232) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2072701) (lf 8926396506))) (node (node (node (lf 1646745) (lf 117654455762972) (lf 1646745) (lf 1646745)) (node (lf 134702591025317) (lf 140749837197368) (lf 134702591025317) (lf 134702591025317)) (lf 138553297895628) (lf 3440955)) (node (node (lf 12013723795) (lf 1144008871808729132) (lf 12013723795) (lf 12013723795)) (node (lf 1135011022429913260) (lf 140748226986004) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 909355) (lf 3375473)) (node (node (lf 157234323734542) (lf 98963563429940) (lf 157234323734542) (lf 157234323734542)) (node (lf 5436416069) (lf 1044956070164627482) (lf 5436416069) (lf 5436416069)) (lf 2007251) (lf 12080685108)) (node (node (lf 90673421238057828838834188) (lf 963872580879171642) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027448525) (lf 1153049059767681072) (lf 14027448525) (lf 14027448525)) (lf 9335178535360133824700) (lf 11543085084)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98962086723612) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015105904783) (lf 9372081008709192351820) (lf 105015105904783) (lf 105015105904783)) (node (lf 134705007239381) (lf 140752253861950) (lf 134705007239381) (lf 134705007239381)) (lf 3383707)) (node (node (lf 81000833945388945089052676) (lf 7527055302971760164908) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 94905178124558541550665770) (lf 120957017620492) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 17248788641) (lf 3457357)) (node (node (lf 963853893275631750) (lf 918829989012013102) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228325425) (lf 1153006177068728342) (lf 4228325425) (lf 4228325425)) (lf 7315693613) (lf 3391869)) (node (node (lf 10846892702916925472774) (lf 138552156323916) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6107521035) (lf 120958896832572) (lf 6107521035) (lf 6107521035)) (lf 7852433461) (lf 1106032))) (node (node (node (lf 172037) (lf 954865381221548060) (lf 172037) (lf 172037)) (node (lf 797232803100295312) (lf 1144030862041186388) (lf 797232803100295312) (lf 797232803100295312)) (lf 119311441649815) (lf 3391773)) (node (node (lf 927837190347636870) (lf 113261241024556) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 9224227823600260169882) (lf 720658413281001486) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 108203214782563297027211302) (lf 3178841)) (node (node (lf 14563877013) (lf 1135002771931398190) (lf 14563877013) (lf 14563877013)) (node (lf 55530505183301) (lf 846764701211131930) (lf 55530505183301) (lf 55530505183301)) (lf 8523735087) (lf 95666437472284)) (node (node (lf 11342766245) (lf 14362214486) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323533) (lf 990893084097576996) (lf 130306155323533) (lf 130306155323533)) (lf 7047159865) (lf 1144027563506122759))) (node (node (node (lf 598057) (lf 113255738097692) (lf 598057) (lf 598057)) (node (lf 33538930286629) (lf 139646433362020) (lf 33538930286629) (lf 33538930286629)) (lf 14564384921) (lf 3440941)) (node (node (lf 14027071633) (lf 9371864818334892130348) (lf 14027071633) (lf 14027071633)) (node (lf 8389107757) (lf 1153025967741452302) (lf 8389107757) (lf 8389107757)) (lf 15638249672) (lf 3424613)) (node (node (lf 33537051025429) (lf 9371783757939645825076) (lf 33537051025429) (lf 33537051025429)) (node (lf 98531217821732469624815622) (lf 1153022670011826202) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13577312604388730732592) (lf 810743599364210734)) (node (node (lf 11745468587) (lf 17046683760) (lf 11745468587) (lf 11745468587)) (node (lf 14027448463) (lf 7969840213335401267248) (lf 14027448463) (lf 14027448463)) (lf 1711436586065690684) (lf 8926396516))) (node (node (node (lf 1812045835) (lf 6711623708) (lf 1812045835) (lf 1812045835)) (node (lf 6936804533563976614036) (lf 124809335472216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 17114521807) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 810743597954924590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516155) (lf 7674638249566820237332) (lf 516155) (lf 516155)) (lf 109412288176133264657432618) (lf 3482023)) (node (node (lf 2885984291) (lf 9372080995515052818484) (lf 2885984291) (lf 2885984291)) (node (lf 7047159881) (lf 120957286219812) (lf 7047159881) (lf 7047159881)) (lf 2056403) (lf 98962757812231)) (node (node (lf 97318390243469) (lf 1144016568389943354) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 990895284463042616) (lf 5839167571) (lf 5839167571)) (lf 1720444884832141374) (lf 954857684640038940)))) (node (node (node (node (lf 1597573) (lf 1144013269854748700) (lf 1597573) (lf 1597573)) (node (lf 8781442908838841073806) (lf 9371900865823608832078) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510330671253) (lf 1153049061109858372) (lf 121510330671253) (lf 121510330671253)) (lf 3260681)) (node (node (lf 774698310208405636) (lf 783720900679024684) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 94905178124557991190806554) (lf 7674638245168773726220) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 827491) (lf 3440975)) (node (node (lf 1677910037) (lf 9298113871936450363438) (lf 1677910037) (lf 1677910037)) (node (lf 175926021685296) (lf 855771900197453846) (lf 175926021685296) (lf 175926021685296)) (lf 16980484301) (lf 3506557)) (node (node (lf 783718705347707014) (lf 13825163342) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 927853687049044106) (lf 140750643003460) (lf 927853687049044106) (lf 927853687049044106)) (lf 2023543) (lf 954865384510095418))) (node (node (node (lf 1220741) (lf 1135009369000722460) (lf 1220741) (lf 1220741)) (node (lf 1466419) (lf 117654455795798) (lf 1466419) (lf 1466419)) (lf 16577650887) (lf 3522845)) (node (node (lf 5435957263) (lf 11543543852) (lf 5435957263) (lf 5435957263)) (node (lf 4094124061) (lf 1153006176531857422) (lf 4094124061) (lf 4094124061)) (lf 131407143297191) (lf 3293529)) (node (node (lf 1269787) (lf 113261777895476) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 972865490777735194) (lf 117111747322053) (lf 117111747322053)) (lf 16040911023) (lf 102263507337244)) (node (node (lf 11879653541) (lf 15435874394) (lf 11879653541) (lf 11879653541)) (node (lf 8117504253868195217548) (lf 1153030367398641702) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1693417238545760312) (lf 1144030862511161428))) (node (node (node (lf 1187973) (lf 963886874261880860) (lf 1187973) (lf 1187973)) (node (lf 93091568025198314593337380) (lf 138001327063100) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1558312547387064346) (lf 3227955)) (node (node (lf 3422724115) (lf 9371900847131911159852) (lf 3422724115) (lf 3422724115)) (node (lf 68723570810909) (lf 1153040261392826382) (lf 68723570810909) (lf 68723570810909)) (lf 128108541313192) (lf 3359079)) (node (node (lf 1279038238836817932) (lf 918833286741590068) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8486430125394151096454) (lf 990896381961420826) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 974947) (lf 954858787440328750)) (node (node (lf 12550758563) (lf 9371864826031473524794) (lf 12550758563) (lf 12550758563)) (node (lf 16040714383) (lf 990896383437815856) (lf 16040714383) (lf 16040714383)) (lf 141304224653501) (lf 126452763590758))) (node (node (node (lf 11476770955) (lf 139646433181724) (lf 11476770955) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 17181925596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 2105565) (lf 3473729)) (node (node (lf 46731190542357) (lf 116559910174766) (lf 46731190542357) (lf 46731190542357)) (node (lf 1040447) (lf 990893083023835156) (lf 1040447) (lf 1040447)) (lf 1958091) (lf 3424627)) (node (node (lf 1351717) (lf 12482986042) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 855780696961564720) (lf 15638012103) (lf 15638012103)) (lf 1728691) (lf 12483338298)) (node (node (lf 6936768500368374268044) (lf 7896134317226884448332) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916739) (lf 1153030368606601272) (lf 14295916739) (lf 14295916739)) (lf 17249067247) (lf 94565516541980)))) (node (node (node (node (lf 1335435) (lf 14227767324) (lf 1335435) (lf 1335435)) (node (lf 3288719405) (lf 1144027563506401358) (lf 3288719405) (lf 3288719405)) (node (lf 9002984002601856041108) (lf 140752254009424) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244301)) (node (node (lf 1171471) (lf 6862999537914772619308) (lf 1171471) (lf 1171471)) (node (lf 103916399648923) (lf 7010591487311040937996) (lf 103916399648923) (lf 103916399648923)) (lf 57731139018789) (lf 3244369)) (node (node (lf 5972893717) (lf 95664223240238) (lf 5972893717) (lf 5972893717)) (node (lf 13356277955) (lf 1153018271696814102) (lf 13356277955) (lf 13356277955)) (lf 7584211047) (lf 3408255)) (node (node (lf 1384489) (lf 139651802185806) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386436) (lf 140751448309840) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8523800679) (lf 963882479369502796))) (node (node (node (lf 188423) (lf 963882476215304220) (lf 188423) (lf 188423)) (node (lf 12550840499) (lf 9372081014206750490710) (lf 12550840499) (lf 12550840499)) (lf 9076770979996205891734) (lf 3227941)) (node (node (lf 9731956877) (lf 139649520484396) (lf 9731956877) (lf 9731956877)) (node (lf 68723570860085) (lf 855771899660582926) (lf 68723570860085) (lf 68723570860085)) (lf 9076870067985174806694) (lf 3440987)) (node (node (lf 6107389979) (lf 12080414772) (lf 6107389979) (lf 6107389979)) (node (lf 954875284410613892) (lf 990882088310046746) (lf 954875284410613892) (lf 954875284410613892)) (lf 1144045712428351662) (lf 139646432673799)) (node (node (lf 15637815465) (lf 15435874404) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898083468) (lf 6936804530807277813808) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1007675) (lf 117656670470230))) (node (node (node (lf 1253521) (lf 116555749425180) (lf 1253521) (lf 1253521)) (node (lf 103915996995733) (lf 1022420481317765168) (lf 103915996995733) (lf 103915996995733)) (lf 14832804045) (lf 3473717)) (node (node (lf 10403094675) (lf 1135001672419590188) (lf 10403094675) (lf 10403094675)) (node (lf 139100905971885) (lf 990876590349172756) (lf 139100905971885) (lf 139100905971885)) (lf 892971) (lf 3506535)) (node (node (lf 4228079639) (lf 954862083760619572) (lf 4228079639) (lf 4228079639)) (node (lf 1646665) (lf 990906277566218266) (lf 1646665) (lf 1646665)) (lf 679987) (lf 1035923580733145134)) (node (node (lf 24741897609229) (lf 954865381624414266) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418185) (lf 1153030368069730352) (lf 62127843418185) (lf 62127843418185)) (lf 9445872513900345131228) (lf 1144052852273938437))) (node (node (node (lf 13624270987) (lf 139646433263644) (lf 13624270987) (lf 13624270987)) (node (lf 466985) (lf 720657313635139596) (lf 466985) (lf 466985)) (lf 1777825) (lf 3178821)) (node (node (lf 83418980840614172431630340) (lf 126455514972206) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8523341871) (lf 1153024868632461332) (lf 8523341871) (lf 8523341871)) (lf 9224444023323630321834) (lf 3375481)) (node (node (lf 99517413531813) (lf 138550948364346) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638077641) (lf 140749300826160) (lf 15638077641) (lf 15638077641)) (lf 958565) (lf 14362386518)) (node (node (lf 8707709974640019669132) (lf 954875278705459276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972369429) (lf 140752253812792) (lf 48933972369429) (lf 48933972369429)) (lf 9445881521099734106302) (lf 95663551791132))))) (node (node (node (node (node (lf 155655) (lf 837768490630152220) (lf 155655) (lf 155655)) (node (lf 91277957943850287122169894) (lf 1144026463994675276) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311307530437) (lf 1153030369009254462) (lf 119311307530437) (lf 119311307530437)) (lf 3449251)) (node (node (lf 42333143965709) (lf 1144052852273938460) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416516248) (lf 990876589812301836) (lf 12416516248) (lf 12416516248)) (lf 17248788697) (lf 3211591)) (node (node (lf 1237015) (lf 837765195719196718) (lf 1237015) (lf 1237015)) (node (lf 139650796044462) (lf 1153049057888632852) (lf 139650796044462) (lf 139650796044462)) (lf 7584194605) (lf 3187075)) (node (node (lf 810742502202318980) (lf 13690945612) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 6107537483) (lf 1044936279357980728) (lf 6107537483) (lf 6107537483)) (lf 8389566517) (lf 917509))) (node (node (node (lf 7158066364012550996100) (lf 16912449564) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583703085) (lf 1135023662652145748) (lf 7583703085) (lf 7583703085)) (node (lf 12618104419557713788998) (lf 140753059414120) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3162391)) (node (node (lf 927820697673220230) (lf 9371756731943835041836) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9224227824150620029082) (lf 140752253452300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 57731273252903) (lf 3539285)) (node (node (lf 14563877015) (lf 95665028628526) (lf 14563877015) (lf 14563877015)) (node (lf 1613893) (lf 1153049058022850582) (lf 1613893) (lf 1613893)) (lf 7449927759) (lf 8926216199)) (node (node (lf 7046766629) (lf 139652204838996) (lf 7046766629) (lf 7046766629)) (node (lf 121510062301381) (lf 140753058922600) (lf 121510062301381) (lf 121510062301381)) (lf 16577781975) (lf 113258623959118))) (node (node (node (lf 1368199) (lf 1144026463994478620) (lf 1368199) (lf 1368199)) (node (lf 1482805) (lf 139646433362010) (lf 1482805) (lf 1482805)) (lf 12691760790363645214744) (lf 3309863)) (node (node (lf 11879456909) (lf 918828888023990316) (lf 11879456909) (lf 11879456909)) (node (lf 4094074909) (lf 1153012773601722382) (lf 4094074909) (lf 4094074909)) (lf 7584161893) (lf 3514795)) (node (node (lf 102264984453258) (lf 7822257255745224917044) (lf 102264984453258) (lf 102264984453258)) (node (lf 56630687948871) (lf 6936804518712649908250) (lf 56630687948871) (lf 56630687948871)) (lf 13577312605488510992464) (lf 94566926286892)) (node (node (lf 3959808043) (lf 138553901154406) (lf 3959808043) (lf 3959808043)) (node (lf 12322920480632667160590) (lf 7231970450385677025328) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1711436586065756268) (lf 138547391594586))) (node (node (node (lf 1646761) (lf 1035945568885194780) (lf 1646761) (lf 1646761)) (node (lf 103915996881045) (lf 140752723574840) (lf 103915996881045) (lf 103915996881045)) (lf 1761487) (lf 3473723)) (node (node (lf 14161207443) (lf 98967723868206) (lf 14161207443) (lf 14161207443)) (node (lf 138551150149804) (lf 6936714443421567451156) (lf 138551150149804) (lf 138551150149804)) (lf 811083) (lf 3408241)) (node (node (lf 157234323701774) (lf 1144013269855060020) (lf 157234323701774) (lf 157234323701774)) (node (lf 5973286981) (lf 140752253567002) (lf 5973286981) (lf 5973286981)) (lf 2007219) (lf 837768495663366196)) (node (node (lf 103915460059301) (lf 102261293006906) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448465) (lf 7010609525898806263864) (lf 14027448465) (lf 14027448465)) (lf 2089087) (lf 837764092583575580)))) (node (node (node (node (lf 1138821) (lf 98962757812252) (lf 1138821) (lf 1138821)) (node (lf 105015105872015) (lf 7896161339924160348238) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704738771141) (lf 1153049060707205182) (lf 134704738771141) (lf 134704738771141)) (lf 3178761)) (node (node (lf 81000834017446539126980612) (lf 7822203208151649861676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 94905178124558541550665754) (lf 140748226920460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14564335777) (lf 3490125)) (node (node (lf 117657945956486) (lf 7896134300734210031662) (lf 117657945956486) (lf 117657945956486)) (node (lf 4094107697) (lf 792721505414152214) (lf 4094107697) (lf 4094107697)) (lf 8389501005) (lf 3416479)) (node (node (lf 10847144904496058220550) (lf 139651667968076) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893214411) (lf 140750106132540) (lf 13893214411) (lf 13893214411)) (lf 16980549845) (lf 16912523388))) (node (node (node (lf 303109) (lf 963872580610506780) (lf 303109) (lf 303109)) (node (lf 97318457409680) (lf 9298194957620464107604) (lf 97318457409680) (lf 97318457409680)) (lf 14430134471) (lf 3440925)) (node (node (lf 1187857) (lf 116559775957036) (lf 1187857) (lf 1187857)) (node (lf 1548349) (lf 1153003977508569102) (lf 1548349) (lf 1548349)) (lf 135805324288199) (lf 3211609)) (node (node (lf 12416458905) (lf 1144009971320356910) (lf 12416458905) (lf 12416458905)) (node (lf 55531042054213) (lf 855771900465889306) (lf 55531042054213) (lf 55531042054213)) (lf 7449731119) (lf 95666571690012)) (node (node (lf 11879653543) (lf 138552827412566) (lf 11879653543) (lf 11879653543)) (node (lf 121509793800333) (lf 1153022670682914852) (lf 121509793800333) (lf 121509793800333)) (lf 1693418338862825560) (lf 116557158842452))) (node (node (node (lf 79791760605869320014184452) (lf 113257214492700) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538930286613) (lf 1144052852273938544) (lf 33538930286613) (lf 33538930286613)) (lf 14564368537) (lf 3457325)) (node (node (lf 14027202705) (lf 9371873825534146887724) (lf 14027202705) (lf 14027202705)) (node (lf 8389107741) (lf 1153029266276384782) (lf 8389107741) (lf 8389107741)) (lf 15638249640) (lf 3457381)) (node (node (lf 33537051025421) (lf 7822338320538517733428) (lf 33537051025421) (lf 33537051025421)) (node (lf 98531217821735768226848774) (lf 7010609509406131847194) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 974965) (lf 11678031918)) (node (node (lf 12550774955) (lf 139654889193596) (lf 12550774955) (lf 12550774955)) (node (lf 13893198023) (lf 990895283926171696) (lf 13893198023) (lf 13893198023)) (lf 141304224719069) (lf 138547391594596))) (node (node (node (lf 2885787659) (lf 126450683035676) (lf 2885787659) (lf 2885787659)) (node (lf 9002857885867424759972) (lf 140752723837016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 17047404750) (lf 3375425)) (node (node (lf 1220629) (lf 9371756733043346669614) (lf 1220629) (lf 1220629)) (node (lf 8523341883) (lf 990888684977258516) (lf 8523341883) (lf 8523341883)) (lf 1958125) (lf 3506545)) (node (node (lf 3422855203) (lf 113262180548666) (lf 3422855203) (lf 3422855203)) (node (lf 13490512069) (lf 120957420437542) (lf 13490512069) (lf 13490512069)) (lf 2056371) (lf 98964972896308)) (node (node (lf 103915728511117) (lf 1144016568390025274) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 990896383974686776) (lf 6107603027) (lf 6107603027)) (lf 1720444884832075838) (lf 963864884028997660)))) (node (node (node (node (lf 1138823) (lf 12482723868) (lf 1138823) (lf 1138823)) (node (lf 8781505959783715651726) (lf 1035941170838716494) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9003002018649834406084) (lf 1153040265150922822) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293449)) (node (node (lf 918813498284261508) (lf 9297942734051098345516) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105016045559987) (lf 990888684440387596) (lf 105016045559987) (lf 105016045559987)) (lf 843875) (lf 3457359)) (node (node (lf 3825410071) (lf 963865983809404974) (lf 3825410071) (lf 3825410071)) (node (lf 175926021652528) (lf 120957017702422) (lf 175926021652528) (lf 175926021652528)) (lf 16980484269) (lf 3539325)) (node (node (lf 1035920284480454790) (lf 13825245262) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1679437) (lf 120959567921222) (lf 1679437) (lf 1679437)) (lf 1040503) (lf 102263507681338))) (node (node (node (lf 1351813) (lf 1144016568389681180) (lf 1351813) (lf 1351813)) (node (lf 3959857203) (lf 1135024762163773526) (lf 3959857203) (lf 3959857203)) (lf 14430036119) (lf 3490079)) (node (node (lf 3288473613) (lf 126455380754476) (lf 3288473613) (lf 3288473613)) (node (lf 8389107771) (lf 792721504877281294) (lf 8389107771) (lf 8389107771)) (lf 135805189808295) (lf 3342681)) (node (node (lf 3959660571) (lf 116560312827956) (lf 3959660571) (lf 3959660571)) (node (lf 7822338331541218279556) (lf 120957017735194) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 17114718415) (lf 112159112134684)) (node (node (lf 12416524453) (lf 917594) (lf 12416524453) (lf 12416524453)) (node (lf 8707800064226900869260) (lf 1153035864956862502) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1024123) (lf 1144030862041055239))) (node (node (node (lf 1253509) (lf 116554273030172) (lf 1253509) (lf 1253509)) (node (lf 93091568025198314593337364) (lf 15235514528) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1558312547386998810) (lf 3375413)) (node (node (lf 1812127763) (lf 963864885774172204) (lf 1812127763) (lf 1812127763)) (node (lf 103916399665325) (lf 140752253468686) (lf 103916399665325) (lf 103916399665325)) (lf 15638003880) (lf 3408231)) (node (node (lf 1279055281468424212) (lf 918833287546896436) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 8486466154191170060422) (lf 1153025968546758682) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 974931) (lf 963865986695086126)) (node (node (lf 12550758539) (lf 7822347331036307374138) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 1153025970023153712) (lf 1712209) (lf 1712209)) (lf 141304224522429) (lf 1135033558861054054))) (node (node (node (lf 13624254603) (lf 126450683117596) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424645268) (lf 140753058463843) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1810593) (lf 3506497)) (node (node (lf 46732801187861) (lf 117659421818926) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341807) (lf 8560117993903508357140) (lf 4228341807) (lf 4228341807)) (lf 1958059) (lf 3506547)) (node (node (lf 55528894308389) (lf 12483067962) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027399365) (lf 882802294725836848) (lf 14027399365) (lf 14027399365)) (lf 9224480056518695862450) (lf 13691297868)) (node (node (lf 8707709976289488486564) (lf 9371873843126332932172) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916691) (lf 990910677626060856) (lf 14295916691) (lf 14295916691)) (lf 17249067199) (lf 1135001672419213340)))) (node (node (node (node (lf 1597579) (lf 14362001436) (lf 1597579) (lf 1597579)) (node (lf 62125695688749) (lf 9372081009808703979598) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002017000365523092) (lf 1153049061915164752) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178773)) (node (node (lf 3154255887) (lf 7527082324569524437036) (lf 3154255887) (lf 3154255887)) (node (lf 103916399583387) (lf 990895281510252556) (lf 103916399583387) (lf 103916399583387)) (lf 107598678076773038304280644) (lf 3342673)) (node (node (lf 5973155865) (lf 95665028546606) (lf 5973155865) (lf 5973155865)) (node (lf 13624713411) (lf 1153025968278323222) (lf 13624713411) (lf 13624713411)) (lf 8523751535) (lf 3441023)) (node (node (lf 3288670247) (lf 14227816532) (lf 3288670247) (lf 3288670247)) (node (lf 12249124497688531386380) (lf 120960775880792) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8523800663) (lf 112159112249420))) (node (node (node (lf 319495) (lf 112156226453532) (lf 319495) (lf 319495)) (node (lf 12148170915) (lf 126450683117658) (lf 12148170915) (lf 12148170915)) (lf 1777753) (lf 3260709)) (node (node (lf 10805715087) (lf 7822257251347178405932) (lf 10805715087) (lf 10805715087)) (node (lf 33539064438813) (lf 120957017636878) (lf 33539064438813) (lf 33539064438813)) (lf 1908841) (lf 3473755)) (node (node (lf 102264984453258) (lf 12080513076) (lf 102264984453258) (lf 102264984453258)) (node (lf 954875284611965060) (lf 6936768489915630878746) (lf 954875284611965060) (lf 954875284611965060)) (lf 62129856913489) (lf 783720902088310828)) (node (node (lf 15637881001) (lf 917604) (lf 15637881001) (lf 15637881001)) (node (lf 1695823) (lf 7010591507102250238000) (lf 1695823) (lf 1695823)) (lf 2072827) (lf 117656670568534))) (node (node (node (lf 1384593) (lf 1135023662652096540) (lf 1384593) (lf 1384593)) (node (lf 103916265447589) (lf 1130506872374657072) (lf 103916265447589) (lf 103916265447589)) (lf 16980353237) (lf 3522869)) (node (node (lf 12013707411) (lf 1144008871808548908) (lf 12013707411) (lf 12013707411)) (node (lf 103916332548268) (lf 846764700808478740) (lf 103916332548268) (lf 103916332548268)) (lf 909411) (lf 3359083)) (node (node (lf 4228079631) (lf 954862084565925940) (lf 4228079631) (lf 4228079631)) (node (lf 4899528773) (lf 1153035864151556122) (lf 4899528773) (lf 4899528773)) (lf 111830139851395718072385586) (lf 95666438012974)) (node (node (lf 26941055082509) (lf 954865382295502906) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418129) (lf 1153040263674527792) (lf 62127843418129) (lf 62127843418129)) (lf 9445872513900345131196) (lf 1144052852743716988))) (node (node (node (lf 11476885643) (lf 126451354222620) (lf 11476885643) (lf 11476885643)) (node (lf 466969) (lf 6789068428839538032652) (lf 466969) (lf 466969)) (lf 2105553) (lf 3195205)) (node (node (lf 810731505810817156) (lf 11677859886) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 140200551866543) (lf 8560172037099036901396) (lf 140200551866543) (lf 140200551866543)) (lf 1941613) (lf 3408249)) (node (node (lf 6641602578041397330052) (lf 139650460008506) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638143177) (lf 846777895753318456) (lf 15638143177) (lf 15638143177)) (lf 958549) (lf 1089626)) (node (node (lf 8707709976289488437388) (lf 9371900864724097204300) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972254741) (lf 1153049060304551992) (lf 48933972254741) (lf 48933972254741)) (lf 17249067261) (lf 95665028186140))))) (node (node (node (node (node (lf 286739) (lf 918833285130780700) (lf 286739) (lf 286739)) (node (lf 105015240155279) (lf 9371981929517390020684) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311307530389) (lf 1153035866567475262) (lf 119311307530389) (lf 119311307530389)) (lf 3514795)) (node (node (lf 42334217805837) (lf 6641611587432091074604) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716906541208) (lf 792721504743063564) (lf 101716906541208) (lf 101716906541208)) (lf 14832836769) (lf 3375437)) (node (node (lf 10256777027746147745798) (lf 9297996778346138517550) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4228358201) (lf 720660612841160726) (lf 4228358201) (lf 4228358201)) (lf 8389501029) (lf 3219847)) (node (node (lf 1368103) (lf 13691027532) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 140749837697080) (lf 6107553867) (lf 6107553867)) (lf 7852564565) (lf 1089648))) (node (node (node (lf 1089541) (lf 17046683676) (lf 1089541) (lf 1089541)) (node (lf 7583703057) (lf 1144030862041104468) (lf 7583703057) (lf 7583703057)) (lf 12618104419007622332438) (lf 3277079)) (node (node (lf 7600842263877932630150) (lf 102266124582956) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9224227824150619963546) (lf 1153049057351761932) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 108203214782563847118798918) (lf 3424599)) (node (node (lf 10805780629) (lf 1144009971320258606) (lf 10805780629) (lf 10805780629)) (node (lf 55530505150531) (lf 792721505682587674) (lf 55530505150531) (lf 55530505150531)) (lf 7449927727) (lf 94560953008133)) (node (node (lf 3825606697) (lf 14362034262) (lf 3825606697) (lf 3825606697)) (node (lf 114912724033677) (lf 6936768495413189017636) (lf 114912724033677) (lf 114912724033677)) (lf 139654554501334) (lf 113258624057422))) (node (node (node (lf 1630343) (lf 954876376337989660) (lf 1630343) (lf 1630343)) (node (lf 31339638579237) (lf 1144052852273938522) (lf 31339638579237) (lf 31339638579237)) (lf 14564384981) (lf 3375405)) (node (node (lf 14026940557) (lf 918828889500385324) (lf 14026940557) (lf 14026940557)) (node (lf 8389107765) (lf 6936768483318561112078) (lf 8389107765) (lf 8389107765)) (lf 7047258185) (lf 3375461)) (node (node (lf 102264984453258) (lf 837768493448773684) (lf 102264984453258) (lf 102264984453258)) (node (lf 98530627489893313900199942) (lf 7010591495007622332442) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13577312605488510992432) (lf 94566926385196)) (node (node (lf 3959775267) (lf 139653412798566) (lf 3959775267) (lf 3959775267)) (node (lf 114912858300559) (lf 7305757426680649449520) (lf 114912858300559) (lf 114912858300559)) (lf 14020088513050675347516) (lf 139646433181703))) (node (node (node (lf 7379454317793767374980) (lf 1135024762163740700) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 134702859460757) (lf 140752723771472) (lf 134702859460757) (lf 134702859460757)) (lf 2089175) (lf 3506491)) (node (node (lf 12013756563) (lf 7822230230848925761582) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 990882087907393556) (lf 1564735) (lf 1564735)) (lf 811051) (lf 3441009)) (node (node (lf 10805772432) (lf 1144013269855141940) (lf 10805772432) (lf 10805772432)) (node (lf 5973352521) (lf 1153049058291286042) (lf 5973352521) (lf 5973352521)) (lf 2023635) (lf 918833288956182580)) (node (node (lf 103915460059277) (lf 102262098313274) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027432137) (lf 7231970454783723536440) (lf 14027432137) (lf 14027432137)) (lf 1720444884832141422) (lf 918828887084204060)))) (node (node (node (node (lf 1204357) (lf 98963563118620) (lf 1204357) (lf 1204357)) (node (lf 131404458745999) (lf 954876376740692046) (lf 131404458745999) (lf 131404458745999)) (node (lf 134704738771093) (lf 1044956072983199812) (lf 134704738771093) (lf 134704738771093)) (lf 3211529)) (node (node (lf 112711552835723) (lf 7895990184446622285868) (lf 112711552835723) (lf 112711552835723)) (node (lf 94905178124558541550600218) (lf 6936714439023520940044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 17248755873) (lf 3359055)) (node (node (lf 117657878806662) (lf 9298086850338686091310) (lf 117657878806662) (lf 117657878806662)) (node (lf 1441185969646010416) (lf 828750302433181718) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 8389500973) (lf 3441021)) (node (node (lf 10847144907794660253702) (lf 116562057658446) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13758980291) (lf 120959031050302) (lf 13758980291) (lf 13758980291)) (lf 16980549813) (lf 17046741118))) (node (node (node (lf 565253) (lf 102260621656092) (lf 565253) (lf 565253)) (node (lf 97318457376912) (lf 1144030862041284692) (lf 97318457376912) (lf 97318457376912)) (lf 14430134423) (lf 3473693)) (node (node (lf 1140973581) (lf 117659287601196) (lf 1140973581) (lf 1140973581)) (node (lf 4094124085) (lf 720660612304289806) (lf 4094124085) (lf 4094124085)) (lf 135805324288167) (lf 3227993)) (node (node (lf 14563942553) (lf 9372080992216517935150) (lf 14563942553) (lf 14563942553)) (node (lf 55531042086981) (lf 891800697484918810) (lf 55531042086981) (lf 55531042086981)) (lf 17114718439) (lf 1089564)) (node (node (lf 12416524455) (lf 139652339056726) (lf 12416524455) (lf 12416524455)) (node (lf 130305886822541) (lf 1153049058962374692) (lf 130305886822541) (lf 130305886822541)) (lf 1693418338862825528) (lf 116554944118791))) (node (node (node (lf 1187975) (lf 1135020364117164060) (lf 1187975) (lf 1187975)) (node (lf 31339638464533) (lf 140752723230734) (lf 31339638464533) (lf 31339638464533)) (lf 977398781112287384) (lf 3522861)) (node (node (lf 1204243) (lf 954857685043019820) (lf 1204243) (lf 1204243)) (node (lf 33538661785629) (lf 1153030365788028942) (lf 33538661785629) (lf 33538661785629)) (lf 128108541313192) (lf 3506533)) (node (node (lf 33537050976269) (lf 7896125296833490157620) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023109831) (lf 990895282449776666) (lf 127008023109831) (lf 127008023109831)) (lf 958547) (lf 918829990421299246)) (node (node (lf 12550791339) (lf 918836585276473402) (lf 12550791339) (lf 12550791339)) (node (lf 13893197967) (lf 8560136023695180660784) (lf 13893197967) (lf 13893197967)) (lf 141304224719037) (lf 139646903238756))) (node (node (node (lf 9597722763) (lf 7516930076) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759956) (lf 127558584336488) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1810649) (lf 3408193)) (node (node (lf 29139004465171) (lf 102266258800686) (lf 29139004465171) (lf 29139004465171)) (node (lf 516143) (lf 6936804515414115024916) (lf 516143) (lf 516143)) (lf 1941707) (lf 3359091)) (node (node (lf 11208532131) (lf 116560715481146) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 828759099197292592) (lf 14027399367) (lf 14027399367)) (lf 1859795) (lf 1144013269854748677)) (node (node (lf 103915460010125) (lf 1144016568390123578) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 990899682509619256) (lf 6107619411) (lf 6107619411)) (lf 14093884496544902529086) (lf 94564040146972)))) (node (node (node (node (lf 1204359) (lf 13690830876) (lf 1204359) (lf 1204359)) (node (lf 8781505959233624260750) (lf 1135020364117262414) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117540287063797563540) (lf 140752253927494) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3326217)) (node (node (lf 918828891447050372) (lf 9371729710346070769708) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105016045559979) (lf 8560081960708442816524) (lf 105016045559979) (lf 105016045559979)) (lf 1892579) (lf 3490127)) (node (node (lf 5972893719) (lf 963865985285799982) (lf 5972893719) (lf 5972893719)) (node (lf 175925887434800) (lf 140748227002390) (lf 175925887434800) (lf 175925887434800)) (lf 15906480301) (lf 3359103)) (node (node (lf 1035923583082487942) (lf 13825343566) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535388921869) (lf 140750777221190) (lf 44535388921869) (lf 44535388921869)) (lf 974951) (lf 102263507779642))) (node (node (node (lf 1613957) (lf 927853678659469340) (lf 1613957) (lf 1613957)) (node (lf 3959840787) (lf 1144031961552732246) (lf 3959840787) (lf 3959840787)) (lf 16577650839) (lf 3522847)) (node (node (lf 5435957261) (lf 11543642156) (lf 5435957261) (lf 5435957261)) (node (lf 33539064504365) (lf 828750301896310798) (lf 33539064504365) (lf 33539064504365)) (lf 9076870068535266394310) (lf 3359067)) (node (node (lf 6107144219) (lf 117659824472116) (lf 6107144219) (lf 6107144219)) (node (lf 918844288368394372) (lf 1044923084815794202) (lf 918844288368394372) (lf 918844288368394372)) (lf 17114718383) (lf 8926298140)) (node (node (lf 15637749925) (lf 16912449626) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132620) (lf 140752253665318) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1040507) (lf 117653784674309))) (node (node (node (lf 1384581) (lf 116554944118812) (lf 1384581) (lf 1384581)) (node (lf 93091568025196665124454420) (lf 16846127264) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 12765696388194831515674) (lf 3391797)) (node (node (lf 3422773267) (lf 9371909854331165917228) (lf 3422773267) (lf 3422773267)) (node (lf 139100906021045) (lf 1153049057485979662) (lf 139100906021045) (lf 139100906021045)) (lf 909421) (lf 3424615)) (node (node (lf 1279055281468424204) (lf 9371864822732938641460) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 8486466157489772093574) (lf 990899680496353306) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 974899) (lf 95666437832750)) (node (node (lf 1417261) (lf 9298086856935755857978) (lf 1417261) (lf 1417261)) (node (lf 62127843434573) (lf 990899681972748336) (lf 62127843434573) (lf 62127843434573)) (lf 139104664395965) (lf 138547391594608))) (node (node (node (lf 10403045515) (lf 7517011996) (lf 10403045515) (lf 10403045515)) (node (lf 1515577) (lf 140753059471464) (lf 1515577) (lf 1515577)) (lf 1777873) (lf 3522881)) (node (node (lf 83417800140907063963435012) (lf 11677679662) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 69823216705583) (lf 1153022669609173012) (lf 69823216705583) (lf 69823216705583)) (lf 1859755) (lf 3539315)) (node (node (lf 55528894341157) (lf 126456320278586) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270277) (lf 972874287273410608) (lf 14564270277) (lf 14564270277)) (lf 2007157) (lf 13825515598)) (node (node (lf 8707655931444491223180) (lf 954875277229064268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 1153040264211398712) (lf 1744981) (lf 1744981)) (lf 17114783935) (lf 1144008871808172060)))) (node (node (node (node (lf 1335443) (lf 737308) (lf 1335443) (lf 1335443)) (node (lf 62125695688745) (lf 9298122900026426048596) (lf 62125695688745) (lf 62125695688745)) (node (lf 9003002018649834291348) (lf 1044956074325377112) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195157)) (node (node (lf 5301739535) (lf 7822230229749414133804) (lf 5301739535) (lf 5301739535)) (node (lf 105015911276699) (lf 1153024868095590412) (lf 105015911276699) (lf 105015911276699)) (lf 107598678076773038304280612) (lf 3375445)) (node (node (lf 10268893333) (lf 1135002771931217966) (lf 10268893333) (lf 10268893333)) (node (lf 14161584323) (lf 1153030366324899862) (lf 14161584323) (lf 14161584323)) (lf 7584211023) (lf 3473791)) (node (node (lf 3825541159) (lf 14227898452) (lf 3825541159) (lf 3825541159)) (node (lf 12249124496039062568972) (lf 140751985180760) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7986798679) (lf 112159112331340))) (node (node (node (lf 581639) (lf 112156897542172) (lf 581639) (lf 581639)) (node (lf 12148170899) (lf 7517012058) (lf 12148170899) (lf 12148170899)) (lf 5973401685) (lf 3309861)) (node (node (lf 11879456911) (lf 837764094731173932) (lf 11879456911) (lf 11879456911)) (node (lf 68723570860077) (lf 140748226936846) (lf 68723570860077) (lf 68723570860077)) (lf 62129454243941) (lf 3490139)) (node (node (lf 10403070090) (lf 138550545711156) (lf 10403070090) (lf 10403070090)) (node (lf 1630279) (lf 7010555466210603302938) (lf 1630279) (lf 1630279)) (lf 62129856716849) (lf 810742499852582956)) (node (node (lf 1400875) (lf 16912449636) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 7674674293757002055728) (lf 44535523106831) (lf 44535523106831)) (lf 2089211) (lf 1144031961552699399))) (node (node (node (lf 1646737) (lf 1144030862041055260) (lf 1646737) (lf 1646737)) (node (lf 103916265447573) (lf 1022420481854636088) (lf 103916265447573) (lf 103916265447573)) (lf 16980353229) (lf 3359035)) (node (node (lf 14161191059) (lf 1144008871808630828) (lf 14161191059) (lf 14161191059)) (node (lf 138551150198964) (lf 855771900063236116) (lf 138551150198964) (lf 138551150198964)) (lf 1007727) (lf 3457387)) (node (node (lf 4228046863) (lf 9371900851529957670964) (lf 4228046863) (lf 4228046863)) (node (lf 5436416071) (lf 990910675612794906) (lf 5436416071) (lf 5436416071)) (lf 2023669) (lf 1135002772535476270)) (node (node (lf 90673421238059478307651620) (lf 954865383100809274) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396576851988690042896) (lf 1044956071641022512) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 9445872513900345000124) (lf 1144052852273938439))) (node (node (node (lf 13624369291) (lf 1144040757645852700) (lf 13624369291) (lf 13624369291)) (node (lf 12416614568) (lf 990873291277369356) (lf 12416614568) (lf 12416614568)) (lf 1712289) (lf 3260741)) (node (node (lf 954846693886673028) (lf 138550143057966) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17047216314) (lf 1153040261795479572) (lf 17047216314) (lf 17047216314)) (lf 7584194661) (lf 3424633)) (node (node (lf 774711505958748292) (lf 113263388508236) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8560262142083443769540) (lf 855785095008075832) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 958517) (lf 737287)) (node (node (lf 1433647) (lf 9371909871923351961676) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486623812) (lf 1153029269363392572) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 17249059068) (lf 1135002771930857500))))) (node (node (node (node (node (lf 548899) (lf 954862082686615580) (lf 548899) (lf 548899)) (node (lf 131404458762415) (lf 1144026463994773580) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510330785989) (lf 1044956072580546622) (lf 121510330785989) (lf 121510330785989)) (lf 3547567)) (node (node (lf 80999653353768227677749252) (lf 95669054717996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1531963) (lf 846764700271607820) (lf 1531963) (lf 1531963)) (lf 14832771233) (lf 3440973)) (node (node (lf 83573018345606) (lf 9371783754641110941742) (lf 83573018345606) (lf 83573018345606)) (node (lf 4228358193) (lf 990876590483390486) (lf 4228358193) (lf 4228358193)) (lf 7315693645) (lf 3375485)) (node (node (lf 56628003282983) (lf 13691125836) (lf 56628003282983) (lf 56628003282983)) (node (lf 5302214667) (lf 855787294031331388) (lf 5302214667) (lf 5302214667)) (lf 7852564533) (lf 917511))) (node (node (node (lf 106501) (lf 918836583665713180) (lf 106501) (lf 106501)) (node (lf 97318457409704) (lf 1035944469373681748) (lf 97318457409704) (lf 97318457409704)) (lf 16577667287) (lf 3375389)) (node (node (lf 927837190414786694) (lf 112161729380396) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 9224218816401005428890) (lf 1153002877996924942) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 108203214782563847118798886) (lf 3490135)) (node (node (lf 12416393365) (lf 1035923579323858990) (lf 12416393365) (lf 12416393365)) (node (lf 55531042021443) (lf 828750302701617178) (lf 55531042021443) (lf 55531042021443)) (lf 8523735119) (lf 94560953008135)) (node (node (lf 7046897705) (lf 14362116182) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301325) (lf 6936804524210208047140) (lf 121510062301325) (lf 121510062301325)) (lf 7986815065) (lf 1135020364721520718))) (node (node (node (lf 335897) (lf 963883575726948380) (lf 335897) (lf 335897)) (node (lf 33538661834773) (lf 1144040757645852772) (lf 33538661834773) (lf 33538661834773)) (lf 14564384969) (lf 3391789)) (node (node (lf 11879587985) (lf 9298077842039919706156) (lf 11879587985) (lf 11879587985)) (node (lf 4094009373) (lf 1153022669206519822) (lf 4094009373) (lf 4094009373)) (lf 7047258153) (lf 3391845)) (node (node (lf 15944730714125) (lf 9297996781644673400884) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 990893083426488346) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13577312605488510795824) (lf 1135001673023848492)) (node (node (lf 3959775243) (lf 16912449648) (lf 3959775243) (lf 3959775243)) (node (lf 114912858267791) (lf 7674692308155511570480) (lf 114912858267791) (lf 114912858267791)) (lf 1711436586065756220) (lf 126452763508836))) (node (node (node (lf 1006739467) (lf 1144031961552699420) (lf 1006739467) (lf 1006739467)) (node (lf 134702322458773) (lf 140754334384208) (lf 134702322458773) (lf 134702322458773)) (lf 2089167) (lf 3522875)) (node (node (lf 14161240211) (lf 810743596478529582) (lf 14161240211) (lf 14161240211)) (node (lf 4228341807) (lf 6936768486617095995412) (lf 4228341807) (lf 4228341807)) (lf 614443) (lf 3457393)) (node (node (lf 2617548835) (lf 1144013269855240244) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 846766900637040676) (lf 7047094345) (lf 7047094345)) (lf 2023603) (lf 98964972798004)) (node (node (lf 103915728511141) (lf 1135009369000984634) (lf 103915728511141) (lf 103915728511141)) (node (lf 941365585509941392) (lf 7969840217733447778360) (lf 941365585509941392) (lf 941365585509941392)) (lf 14093884496544902529086) (lf 927836086473162780)))) (node (node (node (node (lf 1335429) (lf 1135006070465789980) (lf 1335429) (lf 1335429)) (node (lf 8781505959783715651750) (lf 9298113889528636407886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134705007206597) (lf 140752253911108) (lf 134705007206597) (lf 134705007206597)) (lf 3227913)) (node (node (lf 112711552868493) (lf 783720899202629676) (lf 112711552868493) (lf 112711552868493)) (node (lf 94905178115550791936065562) (lf 6936768482219049484300) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1153042465383121056) (lf 3408207)) (node (node (lf 1253401) (lf 954858784554647598) (lf 1253401) (lf 1253401)) (node (lf 175926021685304) (lf 846764700942696470) (lf 175926021685304) (lf 175926021685304)) (lf 7315497005) (lf 3473789)) (node (node (lf 127005338427555) (lf 117661569302606) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980235) (lf 140750240350270) (lf 13758980235) (lf 13758980235)) (lf 16443416757) (lf 17046683655))) (node (node (node (lf 1155205) (lf 102261292744732) (lf 1155205) (lf 1155205)) (node (lf 97318323159184) (lf 9372081013107238862932) (lf 97318323159184) (lf 97318323159184)) (lf 118211661586583) (lf 3490077)) (node (node (lf 3288473615) (lf 11543461932) (lf 3288473615) (lf 3288473615)) (node (lf 4094124077) (lf 990876589946519566) (lf 4094124077) (lf 4094124077)) (lf 128108608413863) (lf 3277145)) (node (node (lf 7969822190145161576596) (lf 102266661453876) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97926090784102505085681668) (lf 936836693758705690) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040911055) (lf 1105948)) (node (node (lf 15637749927) (lf 819290) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132676) (lf 6936768496512700645414) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1693418338862694456) (lf 116557158940756))) (node (node (node (lf 1253511) (lf 1144027563506122780) (lf 1253511) (lf 1253511)) (node (lf 33538661720085) (lf 140754333843470) (lf 33538661720085) (lf 33538661720085)) (lf 1558312547387064394) (lf 3457327)) (node (node (lf 1543675923) (lf 9298113870836938735660) (lf 1543675923) (lf 1543675923)) (node (lf 68723570810925) (lf 1153035863346249742) (lf 68723570810925) (lf 68723570810925)) (lf 128108541313192) (lf 3539301)) (node (node (lf 10478020865789331144716) (lf 918833286070501428) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7896134315035445444742) (lf 1153024869035114522) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 958515) (lf 927837189676056622)) (node (node (lf 11745452171) (lf 918836586081779770) (lf 11745452171) (lf 11745452171)) (node (lf 13893165199) (lf 1153024870511509552) (lf 13893165199) (lf 13893165199)) (lf 141304224653533) (lf 139647037456484))) (node (node (node (lf 10403029131) (lf 138546787336220) (lf 10403029131) (lf 10403029131)) (node (lf 9002839869819446395028) (lf 17181728988) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1810641) (lf 3440961)) (node (node (lf 29139004497941) (lf 113261375242286) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341871) (lf 7010591491709087449108) (lf 8523341871) (lf 8523341871)) (lf 1941675) (lf 3391859)) (node (node (lf 12013838499) (lf 117660227125306) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 846773497706807344) (lf 14564270279) (lf 14564270279)) (lf 1859763) (lf 1144013269854748679)) (node (node (lf 130304812884133) (lf 9372080998813587701818) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430150867) (lf 1153029269094957112) (lf 14430150867) (lf 14430150867)) (lf 17249067255) (lf 1035922479140667420)))) (node (node (node (node (lf 1204363) (lf 13825064988) (lf 1204363) (lf 1204363)) (node (lf 1450033) (lf 9371981930616901648462) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 1153049061244076102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195149)) (node (node (lf 918828891648401540) (lf 98967589650476) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105016045559963) (lf 6936804511016068513804) (lf 105016045559963) (lf 105016045559963)) (lf 59930430971941) (lf 3211601)) (node (node (lf 3825410069) (lf 9298122879135705120814) (lf 3825410069) (lf 3825410069)) (node (lf 4765294659) (lf 6936768487716607623190) (lf 4765294659) (lf 4765294659)) (lf 138554371571884) (lf 3383707)) (node (node (lf 1035923583015338118) (lf 138552290541646) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 120960239009872) (lf 44535388872717) (lf 44535388872717)) (lf 974935) (lf 927853682350473292))) (node (node (node (lf 122887) (lf 954875276826345500) (lf 122887) (lf 122887)) (node (lf 11289668610479358230546) (lf 1144031961552912470) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 135804116066455) (lf 3195173)) (node (node (lf 5436219409) (lf 138550008840236) (lf 5436219409) (lf 5436219409)) (node (lf 33539064504349) (lf 846764700405825550) (lf 33539064504349) (lf 33539064504349)) (lf 9076870068535266394278) (lf 3391835)) (node (node (lf 50031738724379) (lf 12080332852) (lf 50031738724379) (lf 50031738724379)) (node (lf 954873085387358340) (lf 140748227035162) (lf 954873085387358340) (lf 954873085387358340)) (lf 16040714415) (lf 8926396444)) (node (node (lf 12416589993) (lf 17046683738) (lf 12416589993) (lf 12416589993)) (node (lf 8707854107422429315212) (lf 1153049059096592422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1007707) (lf 117656670388310))) (node (node (node (lf 1646725) (lf 1035944469373550620) (lf 1646725) (lf 1646725)) (node (lf 93091568025198314593222676) (lf 17181728928) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 12765696388194831515674) (lf 3424565)) (node (node (lf 10134659219) (lf 94565516918828) (lf 10134659219) (lf 10134659219)) (node (lf 139100906021037) (lf 720660612706942996) (lf 139100906021037) (lf 139100906021037)) (lf 893003) (lf 3457383)) (node (node (lf 1812127759) (lf 7822347327737772490804) (lf 1812127759) (lf 1812127759)) (node (lf 8486466157489704943750) (lf 1153030366593335322) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 811059) (lf 95666437914670)) (node (node (lf 26941055131685) (lf 7896161328929044070458) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434513) (lf 1153029268558086192) (lf 62127843434513) (lf 62127843434513)) (lf 139104127525053) (lf 139646903238768))) (node (node (node (lf 11476787339) (lf 138546787418140) (lf 11476787339) (lf 11476787339)) (node (lf 466997) (lf 140754334580840) (lf 466997) (lf 466997)) (lf 2105561) (lf 3547567)) (node (node (lf 83418980732527781374738436) (lf 11677761582) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8523341883) (lf 8560136008302017871892) (lf 8523341883) (lf 8523341883)) (lf 1663147) (lf 3252619)) (node (node (lf 88253503491431971867082756) (lf 12483166266) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012101) (lf 120958091526192) (lf 15638012101) (lf 15638012101)) (lf 1024117) (lf 14228168788)) (node (node (lf 8707709976289488486540) (lf 954875277900152908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972369477) (lf 1044956072177893432) (lf 48933972369477) (lf 48933972369477)) (lf 17114718399) (lf 11677319196)))) (node (node (node (node (lf 1597587) (lf 819228) (lf 1597587) (lf 1597587)) (node (lf 7583703087) (lf 9371909876321398472788) (lf 7583703087) (lf 7583703087)) (node (lf 1761367) (lf 140752254074968) (lf 1761367) (lf 1761367)) (lf 3277077)) (node (node (lf 5301985295) (lf 810742496966901804) (lf 5301985295) (lf 5301985295)) (node (lf 105015911211163) (lf 1153040261258608652) (lf 105015911211163) (lf 105015911211163)) (lf 107598678076771388835266596) (lf 3424597)) (node (node (lf 10805780631) (lf 1144009971320176686) (lf 10805780631) (lf 10805780631)) (node (lf 13624729795) (lf 1153035863883120662) (lf 13624729795) (lf 13624729795)) (lf 7584210991) (lf 3506559)) (node (node (lf 3288670245) (lf 14227996756) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082829) (lf 127558114082920) (lf 114912724082829) (lf 114912724082829)) (lf 17114783975) (lf 112159112429644))) (node (node (node (lf 1171591) (lf 112157702848540) (lf 1171591) (lf 1171591)) (node (lf 12550824099) (lf 139646433263706) (lf 12550824099) (lf 12550824099)) (lf 5973385289) (lf 3162407)) (node (node (lf 14026940559) (lf 837764096207568940) (lf 14026940559) (lf 14026940559)) (node (lf 68723570860061) (lf 7674584203072756809742) (lf 68723570860061) (lf 68723570860061)) (lf 7047274597) (lf 3539291)) (node (node (lf 12483518610) (lf 139650057355316) (lf 12483518610) (lf 12483518610)) (node (lf 56630151028807) (lf 990888685379911706) (lf 56630151028807) (lf 56630151028807)) (lf 62129722499121) (lf 11543814188)) (node (node (lf 3154485291) (lf 17046683748) (lf 3154485291) (lf 3154485291)) (node (lf 12322920481182758551622) (lf 990893084902883376) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2056379) (lf 8926298202))) (node (node (node (lf 1384601) (lf 117653784674332) (lf 1384601) (lf 1384601)) (node (lf 134702859493557) (lf 124809335210040) (lf 134702859493557) (lf 134702859493557)) (lf 139103053717709) (lf 3391803)) (node (node (lf 10403111059) (lf 1135001672419770412) (lf 10403111059) (lf 10403111059)) (node (lf 138551150198956) (lf 120957017686036) (lf 138551150198956) (lf 138551150198956)) (lf 909387) (lf 3285391)) (node (node (lf 157234323734550) (lf 98962758123572) (lf 157234323734550) (lf 157234323734550)) (node (lf 5973286983) (lf 1153040262198132762) (lf 5973286983) (lf 5973286983)) (lf 2007267) (lf 1144009971790233646)) (node (node (lf 90673421238059478307651596) (lf 9371900854828492554298) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396716465226540187664) (lf 140752253747248) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 9445872513899808129212) (lf 810742494416699420))) (node (node (node (lf 1155085) (lf 138546787516444) (lf 1155085) (lf 1155085)) (node (lf 12416614552) (lf 1153002877862707212) (lf 12416614552) (lf 12416614552)) (lf 2105505) (lf 3342661)) (node (node (lf 954862087049461892) (lf 139649654702126) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 139650796044462) (lf 1044956069761974292) (lf 139650796044462) (lf 139650796044462)) (lf 8389533805) (lf 3449251)) (node (node (lf 810740302977712260) (lf 116561923440716) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1663051) (lf 972878685319921720) (lf 1663051) (lf 1663051)) (lf 8389566565) (lf 1089636)) (node (node (lf 34637904994343) (lf 112157702963276) (lf 34637904994343) (lf 34637904994343)) (node (lf 12544308436063486623764) (lf 1153040264479834172) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3162371) (lf 1144009971319816220))))))
set_option maxRecDepth 524288 in
private def p19647 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27042998355132a2ecc1a1805b17b206542fb8bb103fe300a29ec3011815129e17c8cde832f299c4e089a911f6271c3c2810b0a7a15dc02d84c90b3a14942498a7714ea2f845918a7315aa08045db84a7032e1b44010871706a61be460b84210b552ece47d89a913820d544ca80a7013e17fe1a18acc801317fc0044acf816e23e229ec4d117b614f40328acf14ce2f82567c92914cf2704532c4bf137524a60ca84d111f62edc1008ad501762e8a47cc35d07bd23be62b8b788a7b065429e88ef125204b45bc48ef80b22ecc47c88ef023e2e8a47cc4c10a8223e45338a6504022b3c539c0a100ee23ce03c84f891df23bc0968ba291df087c613453d8a7a2f8426084c3137114f629e84c111dd14f629e88ef843e23e229ec21f0b2a306c29e810b14e615dc4798c27087616ac38086f90dd21c5c36b8715196e23bc384846711fd309e4798b23184e30840ae84211816305c1aa846706012ece5db854117652f6e2688bda984f2c8c6108ad50842305c1e7835497b72f044e38be10982270a5e0c9c7043e23f2494cbe117b616a45e048df91be087c111889291bf24a410c88de8d2b148425345ed8b6a149c1e085ed184e1a521e2c0bf078a01e40514ce38a1205d40ee4ce18b6e16d45224cdf8a4a16642f64cdd8026005409e4cdb98561b1232ec5b30cb933662bf85050b8b16cc2e2464b8dd2192a66bc38518653356616830e8b8f16cc2e34c39838630e2669cae11516051c59b4c6987da114232ec5c518d21972349c6e90d253266543814716511b2e2d98c990b8919260ba86488cb3094436586e90cb119262c384910a1208640df82c1093a077436486ff0c911b56622866a8d231b5437f869099a31ba43654ccf8a421292307c6f70c1e012a1efc3df198f331c0254ccd8d921bfc38646238e06188a377c70b0dde156a665c6ab0c3b1c1430e4cc98b0e1bc637f86f10ab5195638586548c2f1c1430b4273809609cc3574cc7998e183a356c6ad198f1bdc34c46398dee18e23e7c7cd0f9e01920a0cc2d061904fe0a08017027d33160e082bd0519115e619858109ae170a20ec28d0cce115a20ac4150ac21072653c3210632104a64ac5bd0a6a3252333c6670cee1afa63ec5bd0b3e14b42fc4c6f8b7631ba36dcca70bf11a9637f86a489d313a42a18c7d0db5330e3618694998319dc3334cbf8dd21b5a32ec7150cba179e2da85e70aaa0a2265ecc450e0d1ad638b865d0d6a0acc624c5b905d204e4618828b09ce3122618c2e918611a3638b868c8953124c2544cbb8b3214842f24cb9817a028a65bc343094932d62658cb3836e0a12658c219062132be1c583ae995b0ddc0324cab84e6012a654c4af099d321e28d8c868c1318242f24ca78ace0a82384c51b0bc91b7636e84e88c0318043844c7187aa151a304c5b70e2a1c6430486010e0e1adc63884d70b9131ee2db83830a1631ea649c1cd09f1321e2db8c9f1926321a652c5630ae2105a649c6b50bca18242a58c9299471c5c35a4c878b6e114c22884df190d17ae2da85ea9943149c2f54c9f8b661c5438c86090c021c1c35b845308a2135c2a685c2993b037c0864c9b8b16105a115c3f107e6008a113c22b00b6089a64ccc73192f16d42cc85210bcd06e60dc84ce992b0bec2fc46bd8c121b6c27446058c0a1af2649c7070b8532462858c418b6a32442e187070c121ad438a8c4099230e1429385b50a9615342f28c43089d323e38586b69887310c35b4c8d803e04f2645c2d70a2607ca644c2230a89321e2a985e48d131ba43444c8588ba14442ef4c838a8a3206384870b0dc531fe61586e098fb1c5c3704c7b8e32180435b87150c121c1c2e1854d089d31e628d8c778b6a179a63ac1cd042531ce634871489530d0c2544c718b6e113c2a685c68bcb16d42f24c6f88b6162c2ec4c6d8d6a1c5c3424c6b8d6a31a638b87068c9f1ba43274611832214c40c942738dbe1842134c033035205b40bf40dd84d2158c1394091805e07ac04840db81ba036c2b94c6784720a82218c4af06e210c2258c495096213e2632c269036a133a631c1ab035207ca1e5c3cb063e0d3a630c5bf039613e2218c0430861317e06c80fa98bb036409380fa8863064c0108352885710c4215857298b704ac0b24c59808a0dc40324c57974615045cc4c558be62de2629c4950b7a167c2b94c51989e024c28a81f2989f00bc04846378e0a18da625c043189531360d4804302da064a625c193001e0192340c7030d0131262ac8454988f072c0fc81f3054e01bc06180928d0f05d416681e08c07035c07f41e1865a16140428491093e1b2430186490d0e0784273839c988b1c5c32e4c438c021c620f0c50f03c130de24885870a1230da138c23904e131062da8527070a17942a9844e95c70b340ba80f315c519d639083110c0f181c33a4c3f8b06143416785c4987716d461d4c358516153c61a4c3b9876182438385c70a96153c2f4828b187b1c6432fc70b0cbd30ee2da865d0e2a0a2c2aa85e883c302140f04c3984660a2261bc175093d30d614684d90b8909fe2da86b50d6e182430087070e32170c26a85e484fb09fc02f827c986716dc1f5844e986316dc09c828c985f086429482ef061a179c616c66b18571c5c38a4c298b161782613c6050e3d3096163808502a9132e02c805f045d132626480630995) (ReplayFast.packedGroup 6 0x271a33dc9b308ca272420f870319221414221849b0d5619ec197478398d61712368c32d181d1ac6647860108ad1aa608286958c46182a002c9c1163a27242908cbb0e3a1c6c65f86c1000a042c4d481ff938226ec2648579097e2ec20c3c1ff0da1058e28884a6800b270458e89c919761c64647871d19a226cc0c381fd08c626540028c5f138d00161788463132a107c65d871f0c661c64647871b0d821c7465f85990f061e1c2bb870314ca1b7c34a85ad0b560cfc0ce827b08861ac435486af0c86188c6558189013a00140828162963b26cc0c389c10926119c232899506aa042c4d4852306860e142ce83ed163a2fc45ab8c0305f625dc09c84550d761ae465f86a50db616a42114b5782ba05641848acd16ae2f64308c0750c2131a603a80a298cf118c4ca8c5f99ae267c1f7844518de116c2c5841309f626ec62ec3230af212fc24d4c57867a1b7a628c9c11376132425f8c20988f07fc2294c3f87fa1ba635086cc832b142c2e14187830e23ec4e0819507c21ba44c34c398aee30d628585ed185f31ac2e146e98a4a124c23389c9136616d417c86e90e3a1c6463d8c8f138e0e0c37f899f18de13ec28986dd037e22d22ffc58b133d06560c383d311f627044ca809f032a2724614846513520d542ff4c29817e029a613c51108be129a2f6c3ed0a7b0e0c227419585f2166404f81950bd9061e0c384650a792f6e1c2844e976f0ff434f86b89767037c083453d91f6272417c89c1099226ec25f853c94cf04d447cc38308a51c0e231899519ae26ca0dcc32d0935061e0c387030372299c5ed4703830e2edc4e389c11352042c47d8525139216d417c86e90e3a1c6c38c8cbf0d82323c0dc88f90e0615d45d94bb7830e06e44e08bb714ca2f6e4d489c117b60d0c233899497b7305c2338354976f15dc4e089a9021623ec29289c905f21ba438e871b197e1b045d9ca651763167425285ab08422c8a05ec0bd014d1c2e38c8601191e123c4d98c7b08ae261c22c899e83ff04d44104187938229944e088fb0a4a061c4ca809f03fd061e233818683ff27044d4834309261b6c36c8cc303fd061e3c48187138226a42ce88fb139216d417c86e90e3a1c6c38c86c1191e23e438185750b16267c38589ba91f32704292849309f614442898987116a06fc36e838313651c5e004860a8e1712fc382c43d0b551c0e253845d18de261c4cf89b30dff0e0c61946fd807a23e220ec5b908391bde2df8c4688af16cc22b46f5805e3142379c5b318691bb62da8c2e8db7167465b450f8b7a1b6a0f0c50f03c11a5624986948dd316d466f46e78b7230e236fc493199d1b462da8c688d8f16e4662428d8b720a3224dc491093503d601480f4894b124c2524177805605da197c02d065d022e013808a810f009c0434089804e0222082c039020903e601480f8831700ec0c54189807606220c6c03b031903de01480f6868f00f41a34349807a0d221a2c03d06890d2e01e834a8bd316d42f446478e16191a314c70b0c511b0e38586c68c2b1c5c30a467d8e2e1b4233bc6df0cf9190636f86408c771b7c31d42378dee08da32dc6770cb5193633b864c8c6b19dc31a46318cee18c2353c6c30d4d1a8636186a08d171b0c34546338d8618ca317c6c30c5d1b7637486dc8d931ba437346c18dfe1bf232bc6ff0cad1a7e37f869e8cff1bfc36446698cd219fa359c6690d651a6e334869a8c871b04321463d8d8218f233dc7050cf5002638180088c7f1c0c31f455b8dea156a328c6f30ab51856376855a846f194411b404b8c2a012a309c61300951836306804a8c17182c0254acf865a141c2c2839d00fe07e40b8849e8d6f0bdc09c828b0ab216d414684e70aaa138463b87190e161adc22a4a778b6a3282144c5b905110a462dc8290851716e4145428f8b720a3a2e1c5b30b8517262d985c888a716dc229444f8b6e113a228c5b708a111562db8454893b124424e449f8922127a343c50f0d0d184601f8cb88087010c308409181860242539c5bb185124a60e58c8a8e2b010464e46d78b7632121e5c5bf18cd011602283ca8c0700c462e4431835e10c22fcc03118bd064602181908327010c0c94353808a0d4a1abc04506ad0d460228350869f01141a74355808a0d522f0c5bd0bf105f6019817c855316fc15445dd8b76177204ac02f0129024e017809281ff00c407f40fd806203f207dc03101f5029601f80a4815300fc05444b9892a12e22efc0310c0504260208108821b0104086410b8082042a053c03f014d028601f80a0814700fc0514097805e025a083c041020d04060188100896f125425b44b5892a12d20bdc03302f5060e019818282ff00cc0bf41818066060219ac03506690cce01a8332867300d419c4337806a0cda19dc03506750a862df82a0854716fc15142a58b7e0a92153c5bf054d176e2d98c3e8bb316ec2f045398b76177a299c5bb0bb5129e2dd85d8878b00fc1e241978b6633820c3c9c71382061c5328197094e119c5d944a780b6129c2688be0894f016c494419789f627042d988fb1392129c38a87170e0e15dc2e14187938e061c0cb41ff878606561c289b2830f27044d4859d11f6149424987870f06042c2bb8195139214e417c8c9707761c5438e87170dd21be436b8a67094a16ac2d68695023610840c38b1f159e2c620cac8fb1352)) (q (ReplayFast.packedGroup 6 0x4f255cc157157134662c682d5047214cc27782a68c8f191c3364d1781e6094a68ac9610d0e235a689c2fb039a32542b382a89a2315dc2e34cdf8a0e337a687c233055a0a2a686c2fd1655342e02c822c9a1307341544d078e3e29da682c3830739340e07984009a03328c3134cfd8b2617a2287c2fb0a1d30ce28982d70a651ac63588cfd0e3218142f584df186533fe06f810899fb1c7c38885eb0bd213542a585c299f704e417486f385661bca67cc5130a6533de2c98cc499eb163c2b942918d7e1814660871f052133ce02c80fc99e305c424e434d8a5e168c1a684b499df0dec2694ced82ea161c24e429185ee17ac2f484e10aaa0a42328c3eb0b261942675c5050b8533a62c6853299cf13642e24ce5839213e2670c3eb08a1337e196849e999f2e3c14b8b36998b170c63985e889c7138c2274cbb8aee170a1bec58306f932e609a887e996f04740834ca7993e17a2650c4bb096d327630a8706991715dc0ca4c8589ee07da295c385013e14ac1e04c678246042a287c535039a143a62fc05d06693176273845498af04ac1414c5185961722623c1330515308611c826c97eb0a5c09f41ef83de13e258ec11f020d270616a85d8936708cc14749a9855e26560e0828c8dbf14dc27c45f1852e0bf227ac1cb0541061e11c8572800b00144d984f5030d16660e6830089eb11c423b84f5138e16342c585fb127609f44cf89c90b260bc413b85e917e61c6421e8c8f1352335c2cc44f58aea2c7438c84f5139209fc2c983ed0bca26a4293859988c6265227ac46508ce26a44ca83ed070a1b7a0c3c005136613d44e485930b32118c0c389a884ff164c13f4599800a26cc27a89c90b26265429383850bca2fd438c44f58b7a17ec23284670bde17c42f989c7135226542bb83ed0b2e16641c289c10b4a26ec4cf849109e9305e30085c2982714142bf85c297eb323c6234bf180ee02a25ecc1cb07951e260e881d304551b660388c4e89eb16dc3c487850db21c3438386f1194608c42288131027225dc15484f503a2074c115857294ef164c353498787d6194247dc62f02a91e1e1788a76800b00142338463139226cc4d4859b030d09fe2bb827e8e17143416485c484ff09fc22784d709be170c63985e4830f061c302871f0d4d19462c086b104fe113c38c86508d4f0bc42f4465189be17922ffc4bb067a12d227dcc730b89109613b8bf4867f171465e828a864315fc28286bb0c0a3344388849d0b8a05c415580dc800b26544d9838509f626a423583ed064215d400286df138d001600285970aea0fb42c585ff133e1ae44dd843d0e160cfc35285d5130e108c19e8bb100ba01845f883e518250c8600284fb08d614b42cf89b313520fb44ca83850b6e165c5ec89c70aee30e44c385a5133e11644dd84910a0a0c845f88651096a0cf42e1870f0e1a1c1c34986a51946109422a813902ae25dc1e18c950a5623ea328c459182d0c865d8833d069e0c846538c53087608c421186a70ca116962bb85970b4a10f4619833d0d721e1c25a4bd9800a13ec235852d0b3e26a44d989bb17b201740308bf11806261c19f899f08b6305c25a836d1825305e030805d06f2304e0b2848e867f15e41f6843d067d300e22e816297e314b42cf836f06f612d25ecc9bb0af212444d4859707da26541c285b717620d3c1908c5304622ede37886b9089d2ec6296859f097212d40d784d289f726544d98005092a11942d189c90a4e164c2f2871d0e32323c4dd857909f617fc58e89c68bff335c2ff44fb937633445d889c70b76335c4cf83ef088a31bc22d8413082e15cc27d85130bba0c8c12c88b5093e05d449d4bb18a0a31025cac3ef08252d5e19a8412963b180436c4a65835e0642381c7110b85111e647844e86fb0b442e241ff865e19a40254005800a01844e081ff06fa271c00289c108c611942238995139226cc65d871d0e3233446478cd71376267c1f7858b18de116c27d8c5d082514862bc849a86fb001403089c106fa07fe4d4810b0e06265423389c90a4232ec38e871b197e1b040ff4703938226cc2ccc3430a4616742498a650da61b6a1bec0051382118c2328447132a27244d985991976324438e8719130e32fc64783e50e0626ec4cf8331099212fc62b837c8df31b6c2d5867d8cfa1be23c3c6c1097616aa385c6d7130e0cfc4dd44d184ea09aa19fc32d067d0d5603a80a0800b001413a89c10b2a1c2c4e082750f0e26a42688467132a0d541a18a65182d1e1e2ca84650e17272465d871b0d8226ec2bc84bf0b5913460dd84d08dbf113c30287110db3171c16588208da70e141f686d30db2323c66186a708aa0f0c0ab84248cf7116c20b45a587da10f461984230d4a1ae222bc1cd0541112e3c18452889301d4054434181b603ea0dcc50703710cfe5db86fe821f1c6464786fe800b001402f89c1021e119c23189c91352148465d871d0e3632fc36084d10b4a0cfc4e385bb137607fc25f810d0246308453a80e101c610f42ff8572867f119c4e48cbb0e321804647871b0d821c7465f852108c626a44d9857718f6261c1f08457133e112c532870b023e2ec2087c00500be27044ca84d1021e26a41aa834317e2305c2d48c13025a2e52087c9c10b2a043c2248465139226cc65d871d0e32334465f8c8f137631442bc84bf0dbe0d0419f867b18ce) (ReplayFast.packedGroup 6 0x11c6b683fb086137060958b6e9b7f12bc0c94dbd833236ee62b8b6e9b7306445d74ac395862b126dbc3cf014536b60a38a8f018233be1d5809284d309a46d643498182024a134c269023e2dba134c1a7179a066400e819d175e064c2578bc5003e06845d28a5914b612b407182690b1e06a45e183170486128406b8ae70092011c0668cef17920fec07c861b0d020d2420f810a99df069c5e6819919dd36b66db8bb88d0736b43414db7824206641414db58182313a6d9c0a3158936c60498a8e9b5f064c5d74d6f8a6a31f46d5820e9aab0d741a24bcf81422b1205cc48d16dd01b603680b9012512362468bce9aa3003400a80649953036c07e41ff807a0c5c0ff4c5d89960724685407180e201cc27c41a986ee0cda0bdc1a902f529ae0148a6a963b00a408c836514d52b5622d8ad18b161772566c02f01820192373c2ad05ce1b9a2f3c2eb0382179a565c2d91aa919e61ac805d0cf2358c1c980928117076c0454ac7804205fa561c3cf18d12b0602c805d08992a9e0168363195529d62c6817e94db07cc0fc80c30125289e2608a2694d732ac30f80f68abf00cc01781f880d301a4043411d823a035c07e44958a2612542af853314d311c42ec4a63836e0a0a394c0610e511eb627e8d6e892b0b6413e84948e53018c14244958abe144c3948495091a121425346b3824a059224ac7ad092a29ac35985a914e912563d685d314d2125426485a914d9297e0928100949f0a2c0a9862f0cc91eb63d68a62949b036407f487b8982130c4394433823a10ca3d6c5d314bd1da662286528e57005c049472994ae174c52946d590f612fc43a46b3892a1322310cc5d051d12ce394872b00c910de1b98334885f049c08043e38e32197c145436f826e343a1a9c6d506210a0628d85ea84e70dc41b741af807206bc555426184e6110a0d7c42f00762b0c1408ac7007a2b340d784af15aa09842d48ad084c300ec5618a4d149e00f456681af09660984071835284c300f4566803b158606bc2578ad5096610bc1308a4f149a158c1408269158e2b042d48ad107c610345658769154d06be01e8acd00762b0c0d78193003a0d4c568842f05022b1c2d48ad506e2133a1a9c1231aa106be01e8acd00c6017c0d78ad108520d4c00f8108835f00ec56181ad158e06bc2d48ad48867035c07d442f807a2b345268a4f04c2163c2178abc88631884359844286df06bc6544261807a2b34219803b158600f4566843115aa0dbc568826100c2018c2d48283158d09861b78ad1007a2b3401d8ac308622b540868437003e035c5538b1d066e2b2c1fd87ad0b521264563826115812c7601d8ac3050216a4563436f807a2b34091836f08991da612684990ed110be08f810b020e03842174437957a047c01d8ac3007a2b345278a4d086e12cc0718106886f00ec561803d159a293c5268b1d003e00740708193085e018c1a9442f885e10dc2b94dad8c3a03d26d5c1ad032536a606b811d021105ee0b6817a984f162c6134da7847e07441504a658972299425a4d778af235da1aac0bb06a936961f684549b4704ac1424ceb8c0233aa0c1c1b30305368624a85a319e9367e20c83ab082d33d61f78cf49b3b13ec2f24cc587da366a36dc2f11989124e24986da9b37170c6358bda9b331c2c6408c888e07181427f87028df3147424984c10df1365e38786c90a8536562cd85e49b27130c2d54249849212726c8c45f14e5363e09c8b628cfb16ac33e84a49b1b31dc270828887f3195c36086f104a60fe42d74d8b8b5a1b043724c898a0632226c4ccd10d751a2e34586cc9b0f0ddc19a4d858a360bac2ab4d838daa0c326c0c5fb18dd35be28d8593098635bc63b4caf87c232ba268c71d0e363344360849d0b5a05c42684d7f9ae61c726bec2f10cea31da6bdc23904e209ac09380fc8d871b0c3714d419a821c6a65dc4ff197535e6261849d1aeb35d42d64d778986126a6bac6c30df533c66688cf09ae71b242a24d71856617226b7cc7f0a85038e07180e10ae5028603680b9189e024c6a480a10a6f0e2c29b8d5c9adb0fec6b5c0cf01f10ee627584f107650ec61dc84ed076119a611f81d1054d0d6e1ad831701ee19a41974281824206b41404d69804e02d43054d6789de13dc1da4d65825602ec6564d6387f60c5c1974d6185de0b9c4bd4d0b80be342a6afc55d0aca105a6aec51519c919a633486208cd719ac1874c8389fe320a6adc4ff1ab3160c16285c49aaf0c542a286c90ce13556289858d0bb10ea61cf83a909f1102e0d0802b0072044c65544038232033c210810487c7100c205857281cb03942b9426787c60d3a0dac1b5003a036c133817e9aa706a40c84d5188520422255c4ab099d353e06c80fc9a9b01bc0494d4b80f604f26a4c06d0172028a2f3cc2b188a179a2abc5b90aa21b74331871d0bcd15462a885571a8f31dc6a2cc3d0511320e64185c29a8706cc0be4cad806a32b26a0c6c10b5934fe666849a9a7b15541444d3b824e09741424d398c7a184a69bc06100c60a0a698c05b1a6134d602d8059050934ce2bd857d12b934c602c82829a5f1b0438d4d2d82ce05da695c2ad05820b0c3f14d2985860c3a2ccc2a70b320a8a619c1cb1a4a30ca693c129020134962b182a69a4709041534d218182025a68fc11f0215029e05d80a69a3b01bc09e4d1b80ea))) (q (q (ReplayFast.packedGroup 6 0xb043f443518e0e13841a84493827217ac2f484e109be154c20e437186e20d3a00cc019003a04f2246c529043e121633a85ea88970e0c22544319b161512214c085059a2a32201c4fb18ed0f1e11982b7188d0eae2618a26831713fc0c5410389fe040a1d3c2af0bcd01962c9806481af035c65b43a389b61542134c11504d1022e059808a83d3030c0f4437b879230a2074c2d501d10de627e8d7686ef148c249436d85ae30ca0d7c1251a9d00de01b81ae86b714446c8423d855a087c1ad41fb847a07ea1b0c60508a90d6e1738d830dcd0d6666087130b8d0d46622828886970b6467443458cce0a3a199c4d509b2351a0f4c1b103d208ba197c365016e182a18bc0c5012d09ce28885d8836b0ab40da42698842034c0824267817e0f24634423b80fa01ec27c41ff80fa0e420fdc23b004505b60b68d52836b08cc373876904a5061e2df818683530e041cc418b84461c2c095cc810a8d040e10f854481ef0db41a840f588ce265a074c3cb0b1a039627785d881731c842f540ad99a2127a055c11f1765027605d8c68813703040378c4e80cf167421e86f880cb15dc6ce404982ea2e92023c0e701c9001e5b780070077017c02d8164800f2dbc00381250076354406c8b3b01ae2c5c05d8157158900ee1ad805d000e035c58b80d91676005c01d8bc502ae06d201dc00701ae2c5c1ac805d00ca2f1c06c8b3b002e0074210803b17860ddc5e680470d02055c562806701460eec1a5404780762f0c06b8b17022a0d6402e8039008e005c6b480488077035c58b842106b2017400b831700761a040818344807700b406b8b17022a00e40238a5914b600ea044c36d078e0d3a003c007179a02e45e485a91b762ee2033c4a1094636ba032c487179501265478cef179500f61e480bf014500ee3058d690162099a003cae7002a00f400381190075001e01e8015000e00ee5e4809b16dd001e01e804915ce011c066801f00ca03dc30d861f0c7e19dc01d8393013a2f0c1b18d63065e2f14003837104e6133c5d784a1031500ee5738049007600f400f80650e56011c06680ab018a2c745e3406587ea0fec5e18bcb06ee0eac199403d95ce09a4547803d00922b9c0668015001a03dc03380ab016a02b45b78bc7158a0de407480651792047c07a8089178903d658b861b0c46100a044c01701030f1c051406795ce0124547803d007603340238a6b06b2134a01ec03b009200f45d28ae70052011c0668015003e0fd405c8bc902320fec5e18bcb06ee0ccc1c983a3178e02d41b28cab0c1a187c30b80f5011209340338bb9158a35945b7404995ce02045b781a9151e051c59d8bcb01be2c5c095804907ea007c1fd8337178506a600b80150182024c04d8bc907f62f0c04ec3ab1795026e1bd8dc281032dbc573809b03522c5c01e8ba5179602046a8809d025712145e4409d81922f1c0558111007200a402380cd06ca32ac30f80f9048609346d18bb881032b9c01e809b03522c5c0ff8a8f1796044401c8ba50052011c066801d025a04ac5e48bb9049a03e430f863b010205dc6968007175e02746df8bc4813b0d7c04e4081808e02046558365090e2f1a0f8c1f109de07ea0ffc111174a011c0668017002a007456680c1189e04ac37a81d51772072412680f90c3e18ec6968db88353005406f8b3b028e2dbc547811f1599026e02e835906e20de41bd8377178a2f1c5e48bc30232012404d8b1680930dec5e4837717860dc45e2831706f22f1c1ac805d002e108402486811aaa040e1dd83bd1b65026e0148047002e296452d80df1676051c54780a101262b141c981fe807b2b9c0148047002e005452c8a5b01362c5c06f8b3b02062dbc08f8269035200f40a38a8f17962b3406080a101260e9c6d68371158a0e4c5e38bc3178a07fe05881fe8353007c1fa81a917860fec1adc48d179100f6573809b162e09a401d8b6f023e040c02380cd002e0054006803d14d62f0c055806518b20de45e28bc706b602d41c98db084d30464134403b803a00ea01ec09b162e2dbc08f810315ce011c066801514b2296c2558cad178a02ac01e8a6a84cf2f3c547403b807a00ec5e28dbf175d06d66db8ac48207026c58b801f14b2296c1ac8431178a12ac5e1836306c22f245e381230852099c6a8409b94b2296c0da8bc506e212ac5e1809b06c60d845e48bc716de03a609680c91aa1026e05c8bc914b629640da8bc509562f0c1b88ae7022200e40818029008e00740bf8243047a35b430d861f0c7e32ac055867918ca09b425084af0ac22ebc074818d01362b0a33cc00d0156370462c44ab86e2005c00a800d003a007c0d4822b02fe08f42c784ab0ae506d65738111007200a402380cd002e0054006801d003e10c405c8bc9036a2f0c1bb81a9066a0fd4115817f0486163c07c84171b3e187c1d18a8f195602d45e341b5822200a400e8317013a06d46b6409d884200e402380170c36187c3408cab068a02ac1dd809d1b6510c61af826981722f22024c1110072011c00b837906ee2f1c5e18d690cf22a3a023c01d033209a458b8dbd177206840d38ba5179a10c41b8837b06ee2f145e48bc300922b9c02381b5848605fa024cdbd1772069c5e681a1174a06745d78199003a296452d80490369370e0968acc886336f45dc81a7179a06642694049895a064a023c4210092) (ReplayFast.packedGroup 6 0xe0c20e4395872a151a336c2b1055e1fca334c007027d18ee00d863a8cb70f9419b463f87c20e2c1da463b803e0512314c32d01f9172e314866c850734d462d424185da0c420b0c09f02c101f621e8a38800f01f400385fb04820a0c17d8bc0875b05345c442138b1203cc1618212850717ec14183a10d0209f41d642418be60902244c1cb04720b4c153424185060e842fd83f50482293413e868115de208c079893c875b2fac2448b7c87430b4c5ec424183960fd415482a5047209041d0827d0d0203fc0f58a9915de2d140a38822874309f43408bba8637147463842838bf60a0c46f82fb06350a0e14185fb06360bec4118227075a12241d08b6e875b2f2c1d0c2c7116d0c6e238831a850711c41418297063711fc5c642838bf60a0c24482e3047202b446f822718aa2dc2141c5fb05c608e405688df044e0a0a189c3a1075a13e2141c5f317a102b617d8d08800f01f400380ad0bf907a61f5825682f3342c06340ad83960b5c289855f02f215ec189845d140e290c1f5838303d208e415386f7026205c422a8a490d760cb428380ac83d322041fa896704ee0b0c0798283048203fc0f4431383960b5c2898acb0bb2158c141c2a712ce09dc1fa8881149a0b0c07981e984fa2bb20deccd10d122b3a0bcc4950a260b5c0e585bf037a08e45ec858d054e09cc0d981710af605e40f480d9008e09b42c88275137e081e27e8d7883d31254289813d0c7601bc10381f682f3072c11c82a7036605e41fa81e91a9e0a0a12bc38308a907a602c8d0b1a9a07da0dec2d70ed209f41fa85130396095c0988a4d0636117424481b30b9618fc10b81e9037a210c18988708c7f00640d981f71a9a016c0bf45cb8ed209f45bd431b85ae1da413e8be9127e0b0c412425785ae072c28982a70ac629a20f0c071012506f60de82c312c60c4c4aa41bd8292052c53d41b394da01bc0fc40fd89fa130c1bc86c30a89001e00385fc8043030c04b400780fa16fc1fa8257000e089c0e68021090611742e585cf01fa08e433b82a681fb132c531822707ea1da408080fd03662f8c52e8be715da081c1fd84f917ca0c6c19c402180fa06f40038257004216340f04283850609b20f0c3f50ced008645c84cb004106f603e800704ae089c45c81cd09960a9c11c802199661da40d98be8803b1444657400784ae0fd40038131004211742e58489037a18fc4408a49151a281c163817d03c200740b88d7a8c7f0fd4111867703662dba0dec8dd11c2236c46481bb8b0a13f426183eb065a0e0c0dd849a8043001c12b80208377362422a402187ea06ec2c6817d04e6008400e83391af605c445c81bd1102292450382c703c106f61118bcb058e21e4421832d17a906ee1fa8a4d01fa06cc5e5822312ce220413e876901e62bb20d9ca270d3503f646e88e111461fd426180f304ee289c57b81bb15d9001e12b866907ea06cc22e85cb0912196c11c80fd054e007c0de81cd0672048c00386ef058e21e4440884310e21fdc24884fd09860e0c2db851f0c7d1bbe46e88c9065a2dca32dca8d0dde196c1118b6e8367095c0d982390b1a039607282a6836706cc377c6ef144f0b1c16188a284af174c16a82570ed2132c6598a4684af0aac0d9c3f51a6622e4513896711022924079817504ee06cc12b4a279172088c13e8769177d196e1fa8d3311ba228c3fa88c909fa130c0798277065a126c36686cf0d42196c200855904a51be600d8c8c86270fac1c1831308aa323c33646f5964a052c54246ef90220b043fa469b85822042025c04b0d360f7232ac05d00c20592150c597087a16ba109c25303670c3c32a866c8247296c37c88e080fb048c03e85fb0ddd01f609182e50366072c5ec82a1054a15bc12086f513962724289827d0ed2289c09e853100fa31820d9c12313960b941fa81b304fa27243b48a2707ea0b940d986f508ae073415282410ade09f42df85310ed20b9409e807d00ea13e410985cf148f29ac5c04a278992289c5234a8d92ce23844408a490d0e281a523cb8309122fda513c4c3148d012616080488247289c091847108fe11dc23289ab087a2e6a091ca270bf90426091810894d7132c063c0c702c9296e11182191255291e2608a46944f174c2fd847f05aa09f45134a59808e04f2513c7691701265e5f98af107f62fb23b4c277127d08be1f584548197032c11746f9843e225211fc23f00320aa237ac2ed11fd1bbe17289cb0dea2f6413e86ee8deb17f4172847f08ee119437c86230de91be646f82270df11bbe23f847708ca1bba37cc6f9087a2dd237cc2ed122d077e28181de8deb09f4377c93d135609dc21e8b7e8dcf16dc1f586ee8d0309dc49e4679850609ba033c57b00cd111e6ca83ed088e1c6233bc01902f919d603780948c7f322435e86e084e711741394549898613f4668864b0d920de40ef83970a9107ce261857909fa12ac14082170e3a33c40f9417d847205f20d9c58d1b4e08e45ec82a302fb03f406c82711a8609b207ec2391af605f402f81b301fa09b231dc5bb0a2613e403e813c8c4707341e5461b843e12aa03bc449015201dc15345e78986040a2a8c5050afe1272081c51f0205037601980550062014c14180dc89f712ac2c9830b099d135600c8668899f130c257cd41050106ee39481bb09a512ae28d84fd0502130c6bf44a38586)) (q (ReplayFast.packedGroup 6 0x123266fc601182532de1c28527088d32ce10f81bf03bd2ea62fd8c02958b0aac1ad4a738af613fc562870483cf0bc4419417b83ce05ea4d4c2d714e5187e09285f881f3187c07c468b804226a233ac1b9065a1a2a153cbab0ba62ea20e9c0950cea074c15346df839a1b7a5edc3ed17b532b620a83f1066932ae1c186dc89270bdc2494bcd8b022f3211fc1d1047d19b6159866c8c370bbc30d4ca18b0a337a64ec58103292a662dd8a98837316140dc45098a1233b2268c57909a1324e02d84d294e7144c5394c8d856e0aec45141b581e606d225ac59f0969139635c86bf0de23304272828e98e30f4c1da41638b1a058a030c06118e132062c68c0298e301641f3428983860a2218dc5010635315e62b88d698cb0ac4159888298c31fd41a5881098b3236c1a5896298af0d2c4b04c5585620ab4403480f85620ab4407431986320cd2623c58d0bb930fe1bc8c3d064610ec2094c3d8af2364a1a5c5130695124e35b8c3d092530ce66087210cca18141f68c7709be115212bc13704ad30be14382da91f723ec33247fd85761ff2197c5450a860cbc2d54c178666100a5ffc13516c52ff6099833e81c303840864b73826a2dcc2f24bf389fe170a5f7c491193a304a1dbc035005e0eda11ac235050117fe1c085430bfe0efa5f6c0e302192fae2c9870897cf146c6ca44e38b6e179438d84e30e310d26037834897cb0bd429481c31a8d2f8e26184fd0b2615ec38e871b046a33443608245893a09142d64235898612442c985b50af61c7438d8cd10d8208d43784099813208525eccc450d8913ce27981f697ab30ac6228d8c979f30bc66b4bcd857e171a5e5c597087a0fa435286c1084617fc3824bc985fa2e3a322c3a70c890fe613b859307f103f628f80fc974b0bbc5d2410f821e1a9a5e3c27d17f12f165518d2117412f0e651813503d12f061408cdb14b90a4609c829108a12eee17e8c088dd30ba437441b7836e315a5dcc33b17672c0460f83fb181d2ebe6218cd696eb164c5ba44e38de2323c271455b8b6a156a5d2c52918ed2e0e3838c2b05012dfe28d84ff08052dee13b8d288ddb0b2c2e343f985821bb21d1c2eb0b2616d413b8233055a0e8c1fc866116f5156e1d1855b0de233045bdc71b1b190e8e27283a296eb1a9c09a8b739886338257ccbff17fa0fec57c4b4b8a1a0b242014b458b7a14d46494b43887a2e7259dc4c1164b087c6414b1d87f62fba58bc0f315ef2fe42178b0095e304cc59b46b58d6a0aa2146c2e9051910761c2813905d21072577c3730675298e09c81e88c4304dc1f5857b04661884531471785aa1c5a576c14d150113d616b84f4840f09dc1034ae785f6115a25ac52d09692a66289849519c91df61ba833a8cef070415782e90ced08f613b823c840f0b04103471785f6188a389c57b065a30fc52e465b876a196c1db46b583960b8a152c3eb026e1152150c139026621c213dc2a9054a08e41714225828e2a22003c0070b8208942fe4279822e0ffa112c00505420ba411242358b560fdc1bc4225800e0a842c082b309fe171438386b50e1e311438986070e2218bc40e813315320a34145831102aa09e413d84e109ce08d411280270efa1c5c4d74641831218963208624959f235c10c891a85430a8400245a9826a054a150c0070b520a844b8827709fe16045678aed0e1e2b9a576c6c904ee2b3c23388af1322147464484c3135d2b3e567870f15d92b3e3648acf074224da567c2fb159e23d2150c5a9000e25c42c0846515de0a8438588ae95df11942f983a115de0a8638686c105412bbe6ad893695cf17243858ae695db13fc2e482cb10390a8615089a495cf0b2c3f04acf8bce26ba562cc170df52a66165830e8b53001c2c084ff0b861c1c65183eb153217cc238847f08ee113c26f8ac5190616a45cd4ac586122e3254cca99000d2b0e014802d08012a662c084ff0b861c1c651870d0d820a84233846519ae263a547cca30dfd1cae02c872a81b7036c07f46e9827207a43338d0e83530f540d446698dd2127a29dc32d0b0a12441c1850119a21a2436e81b90a760e62003c669000e2722531c27714c51a2e3458d04951b021454d4a8585620b9c0e18137148e199c1464a7b994607a2382c57b0e0929b622a84e705190a862bd82a08e2f13f424885b919a21b741bc81c5038e0cac19387168c4318843294a6989ce0a3a531c2331a2d29761968378948f04dc0f449a99a422dda0eec4c303b918866518c450c411c162cb87048d9f1554129464d80c2017c26941dd8a061274367867f0c9a1b940ee865989c21512103c50302ea130c103849d0aaa1962361c3d50a85193e28e84c309fa0cb41ea83790d86150a003c669000e193c4d4897a868b0d140f449a9917220944db82e9026e088c15783531351289e2658a628c9f19a42fe83f50c9e289c3b4827d127e0ab452385d3104a03cc4db813714b72d1c5268af0948f24fc13e83f5104a03cc5768a4d168604dc4db4a278c9e19a42fe800705b20bf409f8825136e0ac409c82e91695193e003866912f5080e32786c9040615140c28ca08ddf14b42cf84b687f315ec1fc46d386861b4c1bb41f989da13dc0fc4669800e19a451385fb136a0ba409c86ee944f17ec4bc48dd84460c4237bc033005e07c2377c4710be62d4234dc133027221ba33bc3eb0272) (q (ReplayFast.packedGroup 6 0xacc1758333182e0d442e240d598ca20cc16589ee81a3000c02a80330062014c33c4003848615d4292823701aa165c1f4843d000616dc0a8850518262fbc387870d0e0e334434f86a50d82328c0cf83fd07fe16bc2d5832701a2045c25f8cd707d2108c6708347026a1a0a0a8c5250b1a054426189c682a3035411b85970aea10f42d586fb191e000c1f48451026a278a001c00302a2163415e855d00060994296815101aa08dc2ba846717961c34376884884cb0544001858d04ca09e415ec467142909e611b85970aea035421e8525097e16ac67586fa84cb119c509415181aa08dc21e83e90b2e000c292857502a2099435286c1084616ac61e833d097612d452042658aea149448b85050b8508de11b80030b1a11944d54237800608dc23289a4846f0354001846708ca171c4c7419f8656131424d40d5846e16d40cf85250a0a03542c7857512da0acc2e4870719460acc1c282e90272055419f425f87da04e422a419f8b1e26342338002832f328c6228a6c82d70af43638cbd19b105562ac845482a3165c1a185230cf90356002858d0b1e268406a851f0a4a130c2ba8b2481ab149426180030b1e158c06a815110a61fdc573825f04ca0c840aa40d58a4a130c27e80030b1a163c4888a2305f60e8423388cf02aa283c11180d50d75054629284c30006163c0a88c130e0e328c47881558006163c2b180ad02621194233845308a20e141f68a0a82a313f448782fb05960e842338cd9119a2834387822301ab14746b940038006163c06a89a281e30afc5fe408b8a3a1b0a001cbcd01aa1494248858d048615d40018a4b0fba1f6427e8197148a022c21f844101e214741c28c970d76334436486dd093a15142a1832f033e09e2078c58d00060354045843d1472118c50d408b81aa000c2c68a4507d6065c3ec87dd14962f3429282430aea220c09a871302aa286c078808b0e021c142318a38811713f42488cd109361274195808a81e30fac26f84550d72118c36087051471022e364813507d615142a1819f016e0f7434c86970c72183c30b832f01e21b741ff83890d46022c318815082ab29141f5819709fa1f643ee8491048614741c28cd702aa1aec35c85b119a21b2436e869f093612742a28543065e05ac19581a104f30f5c69c41558df6323c64b40038a4a304c50c8bcd0e1a1b04382800302aa118c28e80d51331055606a89ac80071c3c3648bcd0a4a141413c85450a8602dc6688551033e000c2a9857509360cac015870d0d821c1c651869f0b660354248824302d60e1c309863d065e1af41c28154865f067c0eb816902ed09e60018553179a1c34360869f0e1e1b2466880d50a4a15d40b5878f0a0a15142a180b70aa2067c24d832b00561b6c025416b888209e42d8415581aa26da001c5250a0a2f342ba870f19a2126c193832b0aa200ac38686c10e0a1b2438386db0b66035424882430b5616b422083f709ae2fbc0b58155146e320c2a180b700060cbc1ee87a90d321ef430740038aa205ac26b802b0006184c31e8c8902ed1ea623187a8865f16ac2208ca30b660cbc1c3ccd70f890cbe2a180b700560cbc30980090c7a0e1c0bb81d70d791ea61ee87a9198d055638686c1179a1c143838ca301aa055251bcbcd0e1a1b0438280d5143214744cc84631359055651b8a4308c6055264bccd714891b6e36d81b898e713dc1d74bcd8a4a130c50cc0d51391055666b8a188107020c0aa4b3b865a164c28d84c306f218a43628cd118561c0463b83090b5919f625f867c947714142618c130de3146c2c9870f0e1a1c1c36486c1185615142d6830905011b6e6668c9c8d87130c36145b58b1e16344d044d7898e06842a8444f988634b211bc58f1335035653b8a3b179a1b6c59d85250b1a15d438c8c8f19c20fac22784df09ae12442c985b50e361bc406a8cd70dfe1c743648cd1048632e42618a310a86151424e843f016e0f740b582370d312f3636d89178b1a26d2486c90d08c6245a59dc5930a4a2cec5e68cd90e0e30ac17585e8979b2cec2c6849313692cee159858d0562208a51dc58d0b1e268436dc5930a4a15d428286da9463164c5f58d2f1879278e2c68822930f1c3460941f7827e35340e581f683b3139c0ec40c381863532369c5eb0bd2138469e455587d60cb42004403857e04cc2018555067d171e29285050aea2f3a2d2c59d0da514962c7899d1a52149432889ae8a4b26fc232855d0a4a14b469485750b4a28c45e5870d0b8d16964df84650a4a14b469489a70aea15742d28bcb09ae170e38685c28b8f1bb44344525937234a42e38575000a149459d45c791ee261c2e389bf0b8e157429a80070bc1261e2e389870b8e26fc6948d330e0e31146518973103e26bc15f8c48930f0bec4df45c78b8e0b94694881f0aea26e46398c968b8f23dc69485750ac60bc44c38bcd13c6115c15585c70e0e30ac51d4bcd9a52261c51d87190c022f344344a3b992e28ea4c3c593130e34a2699cd290aea171c15982ab0ac62b9c376882e9a5b149c2f2416185da0582694c58d1379345e2c98d4117d50e7638786c9020507660ec839c97c72f8c5f54d0b887a2d7a639cc730dd9342610f831a99e309dc66ac2f119aa33f2677c51b04460b1c6be4bff827e2ffa223c383088d33b613b857d0b5933a628d844699cb088c18d448d85de) (ReplayFast.packedGroup 6 0x1f343eb822d09a6001c10f84c30f62116c5ee4025804a070c2c982710e42181c1778207043a07e40f880dd0e8a0aac658421d840e00340288055045a00940e1803312521d141fc821d0ed5081e006805100aa08b401281c30066186c103879312521d0c1fc821d0ecd081e0e1861b05de164c13887210c0e009411e876703e20374103874284e32e940e1421d85aa0372103c2ab11b907e62c981c30f2a1dac0fc82b70e6d009601287d50386186c3e54203800609c20fcc23317c907c6006805100aa0b6411686f68287161c103412b8a2a13fc0178033006a07c40fc821707660f4c0958bf2804b00343a580250f0a13fc3b88143057e1cb2012c025043a0d1c11082030e7d0d1e2c0857f0f55080e3c281c3043606fc10e84ff0a3600bc01a82ef0e160b240c58b4b0d961c3c1e985910f020ee41014221801a0144017803300aa14540e581f5845a07d210ec1c305de1e1410e87731706327210ec0250eed070e006874a82870bd40e14025806200bc01a8143082a16d401880350286105421d80250f0a28c43ce41438286106401287850a361164399879b0f32166c1658608828700940a18459081216cc3ce4143804a1e140188035082a10ec51885c2804b322c3c28707185600942ba854b083231e417787850a3600343a984470ea90096222870d0d821c3c36483f50f0a13fc28d800d004a1d5439183470286164c20f85450a8616ac2d6821d04420f6408d8260888b1e1428d844719221de42318774868f1c1c61587850a3636543db41c383860d1a0a0c1410bd50dae0798af4854f146c2a241758a363222006c785001a05d42bb8a3b0efd05d60ba878b054e0dac39f42a789061e2c22281750b8a0a9c2ec827700aa014c142803100ae1e4c3c8879509a61cc426180f315e5176600683a30eed0a9e006802f00661d9c39e8765039214540fa836b0ed6085c15387628b8b1e2c0ba80dd05b21cfa153c2eb095505d63c5877f00aa014c2e28243050a05d401982a704ee0b045d342a7806609dc15345c58b8a03743b045c58b8a1d8416a87708b8b07542418c2f0eee0034068823105d608d43c244458efe1114006858516761e12222c4830eed1066018803507de111420c44838bb2171400685e300aa015c31185fd09a6120c3078c91088218f425f84c30fa21eec1a687a48c7b1e8c23187b88907120c61184871745188e2ec800d02861f0418287c28c1f1f2c26187d48bb300c401a845b082a10ec25b800d0b8a1dec1c185d90f9233a43dc45d98f0a28c400645c78a36111a2e1c79d006200bc01a85c28b8b00c401780350ee6170e22c84150b6b11d41d845b3806200d420a845b0f361e8422085050f32310423187968b6300e43544483805e00d45528c11072e306a225c23901a1050e3e084c30f7d00360a1800d0f19106e2488cc8872313fc2e4400d80a601440b2800c828b04e42bb850b089500360068003072200c401a80d10ae211b420c400d80aa014c142848308361dc4006800b028a1dec09c8b26883709dc3b04391806200d420a84830a6a00bc005801108f216cc20d857108ce11dc23a83b10ee203441c885b115aa2a6416d45b3806200d420a84790906000c2c587710b630b745c485a98566203a241c031006a120c20a85a908ee32522d4c031006a15742b2841a89070bec01880350b52158c24185710831120e2b38483192916a60e6800d001604f4154444d96562ae4588422595be089459941db806200bc0198a7d03b62b920a1c78d0b521134006800b028511362d8877700a6015c232844d006200bc3bc843d16be2bf454f81470e5916c600387768b531ddc3c685a9000e344a2d4c1cd0f1a0bec00385a886d70b5c1b545a98a6a014c028805500ae31f46258215001a346a2c7c27717f1157e1968c3686d70724289855e86330dac18c458d85e20ba448345519a4e000c654440d8b7616fc16e4405880a10342b942498986146c28285930e121c740328d1719a209221eec36507ba1ab4221454f818204b40b245258a4a11cc23f8a6e8a4b294c2388a568a33030462d4189833a06220d5c1ab032513de05d86b289af0a5c16e42b985720b4415b89ee8573220c15c883284bb097413e442f84ba10ba262ca49098a259a266c5190a3a285a25cc05d097113160ba88e08973016c26644b787de11142c5867a895321e425f887c86e30dc438c42a38d6a0a8a24dc21904461d6a220c3ed04fd065628585770982365c0ca443f975e34b2183c34318290c162bb84ff0a36164c21f8441060a0c1c2184441887e15dc27f851b0b260a04257871d061635ca21fc4ff0aee1bc42e444238a2a32ba1dbc4f709de0eda15ec5130bb10aee15d808511f60aec4ca4185870604d415e4099830a02621ffc12119fd0fde16180f30b510fa61588492868f14a41a343d78b3630ca1e3c2d50c450e2628982d7039634942ec4387857e30ea1b8cc8f04c909e62ce827886a30adc09b89b2868f19741a3854f1a890d1e63b854b0cb90cfe17483c6866713fc2e2432f8a0e15fc2e2432b8c0a1c7c35f8cc105d61b4a0d6c4b9096e0c7c1b8416d800605b40c881ad04d50c9e1c182bc8643328c615845308a2137c2a98c76857b114c6808c2484f3148c2544265870a114a11bc58901e609520cfc0ff149a348a0a8c2f718ed045e2ac85530a9a))))) (q (q (q (ReplayFast.packedGroup 6 0x302a102cd2b058e22620c8c19116c502f610280bc8b6b17dc1a745b3966e2c540ac8b8e8b5b11e423bc477174116ae60c8bdf0a82308a2d2c1eb0041160e5c68b1302ba2aea2c0c38b0a220ed22b6c23903a515a615882cb058e23022b0c5bd14b1155e27f85558aee33120fac00b03e912ce5bb8b8906162e021c6c38d066d12be25784b315da2b5a258c05504b212c22a8c4c312e5052e5c48a8902962cca2a5cb13171a0564599403380de00ca279c4ed19090eb627584f283df2b7c1d68a8883c7078c0f744b182520d0211ec5bd0dde12d411e84b08a7714541da44cd8a361332299c223112d14c627f8d970b060cca226c44d172d0a7614e857289df13bc63944ad82b22ca2226cb770a822e7a1a7c44d095a2ab40ae8b04863f0a4c2b9423d863e0d3a0c4c23d171d059e0b3818889f72cdc55e81571629137e111821f111d136e66c857f1a7d084610f8888839f073c479821089a3088c458426d885a09b2267cd2b10060abc3ef44b38292052c53c44af99322b6a256c44d02b6056455444a584122fc224dc2391025065e09c81968907088c44544518b12340a225c2d70dad11161f68450885314c454c441981b23472204c5630ae2104a202c003138109be13787ea82df05bc0c043f98b0a16244b243d9917a04d43f143cd96822d6c2a08b64878b08241e284f8877b000c11c82d501c90ee62fd8c26876f0bc41fb81350642189a1d9c5790cfe1b0424e85ad02e209d410342cd859a0e4c0ea8b671a4210a21cac51b0382088c17582af074e077c2ab86e107290e763838d7086bf00e4134835f0d290d666158bea868f137c26d8bb685cf088c10c89088517156414541df8382146c111864503bd0b3e2568c4c853316dc6554095812a025c00b8cf283f700ac01481fa805b00ac0168587093d07ee34f86571586156412a400b801607ea142c00b0f1108ae005822a8047002c01142718b7e04fa137c7e70fde08743f6426d8ada15942b4856117d909ae53a8532847b2af40ae8b14845f045421083bd07b9022e27e808a83b313640ec422d8b022f3a114c5bf0dbd06b627881ac82a3149c0a842218b0a155210ec5230b4906a62bc81a8810302fc040401d88ba007210dc0031841061e0018186840f000c13541f5800609b20f8c00309a105f6001817c83bb15e40ee41db8b6e14ea0b0c13502c1070e2bc84fa837f164c25741a98b26133a0cac501035105ee131817a83232c840ab8ad282572fac66d837882430f441e684f8820f0b7c171829901bb000c13740d18242041c085843501c5015e66186ea80ab04a4202855080a713f427f89bc80a316fc11c8da08093129434883be806b1474364869307aa17fa019c3f3027900965c78309170900465ef80211545003e6518c45189100362c08783045d002e006874b001600443b8400b801e002c15982e70aee0344118835905110046225800a801f00443c5400b802200340078055004a014c25d800b0faa1f2c25e80350fa5002e00580330f3a002c019879f0986014a019c053025600cc3a284c30e8500ce029800d00661d6c261875680671d841678033043606fc06e4033825600340288055045a1d8400880330f92126c171804880a7002c3b0805300ae1e7c09587450c921f2202bc05300161d8400880570f4204ac3a386490f9504ae006805100aa08b400882210321015e1ce8d5a80a7003400581c30ec200443ae875b0e9e1d342c1851d1b321cec11082dd025500c627585e08017070c006800b0e9e1e9400887a70ec2356c38786c90bce1e8a005c02500620034005875b07aa1474008875d0a161d84007805500a61c3c3648543097600d2029c50b1ab100c6006800b0eb60f5428e8759002200340ca875c801700943b0801100161f542c184650f7630d43e0400b80a2015c0e1839307ce002c00680a500660f54018809f157d00c6029800d00a200c402a822d043e2ba2029c761001a014402a824d00a608b410f8bbc80a7014c02a82848387119c012c0250fae1d843e68025001a1d7c00887db1ab61c3c36485e6836b0574585419185ba1bda06ec5db0e1e192c671877e806b0644377402f894e144c16d4011806a1cd40068757004a0154029805100ae1f3c06e802f0f9206d43ce80110f5631bc289846704521d0c3d183e7043602141ea8a90802300d4012805500a6014402b87cf0f7e1cd40da879d09a61f240068757005e070c11487430022086c04287c709822a520e1c00d0eae01440198055045a24a45428792836b00d43e4805500a21cd4006875701ba00c4613845d1902070c3d5876704521d0c079821b15d500d606e800d00a60144018805500ae06d425984d3006a1d34613845d1902070c3a8874904521cec07981db15d500d6006875b09861d5401780350ea231bc22d85131542021439d4035898613f40188035037619d4196814715f5070e289800d00a200bc019805508ba0edc0fa41b5801a014402a822d0af2070c10f821901ba00cc39b87450a2607c44948c6f0ed61e543d7827703690046006800f0022015c233852d0b3e11941a78a6483870374103845b08ba087402a805709a6070c3d7832d0f3d087606e803517ad081e06e80250022015402b84d303861f5c5ee84bf0fa212d40fcc46708ca0d3a0e1c4c317c10376012800d00a2015402b85fb0ebe) (ReplayFast.packedGroup 6 0xa760af80050e0a146c223839710390626061815f053a11c437c831f000a361c14d83a10312289c47741898a4a0e84203818708e216fc28b832b08c610d40c483918c220092195c52508d61c54377431f800a0e84143849b0df2115c3fb82271b0e0bb42c6429d8df210445fa831f0435057e230815f08ca030c14e813f08e210442ca429d8186057c2338471081e101c20880050b2a0a7438a8c7d0312184463484b911dd0c7e69b833482bf0e440af813f08e20dc459b415f81860e442308525000a11c419183f50822101c207832b083e118c27182f117322e745708a770b262e3c1b281190e321c7c6778443191e18cc35587310c3a057c2448523082610d418f415f971e04c45fa815f17160b0c088432b882211c44e582f10b2a2e3c37c8bf50cf20caa271ca091496291450d870b18da06521c8c0c30e5611c41c8813f0d350e462928471059616fc0028b8b08c2101c20783910a46138c2ca82930ae50e4616583910e0e328c5c58131199e0bc438589b68e57030c20884608d370bf42714371826a1a6c4f3429d8a4a16f414e427f903a09fc08b872a82a31a6c1b88150828b079c32e8cfd0a161c6441d88270cbe180467d40d581aa210c438814510651436286850b0fc91cc646c8a67118d1cb638a81888e5720ac2208832818700140618823103a0e5c40a871388e2119c2328c390e46211a1cbc4710aee2fcc3838c2b17d6210c61c886708c61c8c42740c38e2626d4389813508e22cdc5c88b9901862a2c1cb89888187030c6a685c311dd1c8e1ea8b988e271c4c391847108ce2e644c883d513051c8e2bb8bf30e0e30ac5f589b68e2715dc5f987071856328c5f5870b08ce119409a844504ca114c1c189f08e1704d4222826508a60e0c4f9846313f90e76007839c8e1331ac2224703826a1c0c132444790de210422388648e0b220c421886710e230d42bf88788a47148c669470186b21c1a2d2c4130b4a334a03ec07d145d138e6698b8f00da138a2caccd300da165237bc00710b9165627d810b0e560432294c2fd069d138e1728694899f09dc49a42f5855a0bd205cc5290171081610284ce83bf0abc0ef44dd8b2616521a3c4e309ba0d1a1afc11506bd08be058822e871b309c1c646f590ee0acc41746f19446283c515821d143910b621a842d030d1bbe09081888ddb1bd45b74573886a15ca0abcb27156a055c58644ad970e12b458746eb984e1baa209cb8b08262b82375c58b16ad1b7e09a813313c9082610481208dbb34d404b463f88ba144431f46db852e0b6a36ccbfb160609345d644398d962fe2209c149166d0c6621c8319082509e63b4859304f11b4e6b088fe8b2b16544e243fb95fe30741fd8c0c8d9709dc499427987861da413c8648892b001c4d143ad892a0eb2335c2c30cd513ce26084c3124109861b28260840b0ac410243ad8396144c1d684f309f11b1e09283408cd70ac4165894685eb164c13b823305d62f543354289805e2b4205cc2f501720a22227c44f11b51b0e52f81468a8f151c52146bd8d0e27fa35ac9550286280a356c2e711891aa610c88d28d4b223c48d88e7028624620e1c2c3058e22840e188b08d47001c512444f810a28021e1c277126d0d0e1658d1084f3113c132409986861a4c65f83c3013209e234cc2db0dad17ae5268d4d0655149e66b86050e3e1e1a0aac52702a9151e4b188db028628fa0aac137070a055220dcd850a8e01fc1bf8c7087c7001c516432b95c217ac5c5414d954630040a68b0082ab0ac4195815507c50916360857d09fa130c122841a8d2f04dc145c28b14d9139627284548023088c00845098986142201ac501006901261a1804889cb16e427243af8646136a039c073075d17ae0a68a8a8b030b5c15e43e385d60f8c2f5445f88be16022c6c58d17a51a466568c9a81131a4455a40818102006c0444695966e2af40ad8b8e8d232c9c0ad8b7c8d071c6c360871d19a2130c0f88571187d19f62ec89708cf7130c0f8467998be3532031c33b0672018c5634317818a0c5c36c83a88acb159420946758b36206a336c4ff0a061fca15cc2b912920afc4b445c380ba324a2a8c2f70aa10bce2e182f285f30bdc17c465d8aee33da17cc2f91209192e1618cf08947128c40345ff96262e4c2108b9a8ad315a42ff40b396ee02cc544464984ee24c205cccc10171170e17585c28bb308cc49b45c385f2240a179c9ed05e624aa218c4fd086110365fa84fa863f103418f82dc8b1313fc643415d8b1205740ac815b15550576558815d161116265648b1b02ae2d4a181c2950605037e06f8d1c86eb0dd41d8452380da13ea258cc0916420574569405580aa158c25844db8a0a136a0fdc58903f50e562808394822304446b5440385ee100a024c523009109262be8248836b2dc40da8ab28b1b170c602456b85da1632038c0710ad5079e17481e6804b00945bc456f861230222b5c5d9189d12c62b5856f09610dd61ba838d0ef9191663c8c7f054d18f610f82231119188e27e85031161122e2458ba089a3130c26840dd85be0b740f680dc8c1f144c6c0460980360cda017c02f0b160b72017c02f05b916b627f85011081051e5b18b01028e2a8a14ec5f505390ed623685ac871b0ec4288838d076917fe33687e3059220c22ecc51503ca13e22e2cb231632150458f45c38a82)) (q (ReplayFast.packedGroup 6 0x119c48f89190afe141448d851b08061fe2137c2bf026e2d32135c2a1106604d44f4421188da00820ffc4df159d01e603c80c283ef0b9c10886ac81b7087c241402180fa008406d81c38386207409f85fb15e2070c22d89d90bf611945a189e0838711740e188150386116c40c88130dd219dc2fd87e1069620020e1c135027e17ec59b40db80fa008406d81bb8bf611742878d130bae1be423381ff04fd036e22e845b0bf6067c08e80db037620043fb822704fa09dc10c8b6c837717ec0cf87e083031fbc260826e81b7116c22e85fb033e047406d899b115e24dc4c18687135d036e22d85fb08ba067c08e813501b6060419381bb07ee189c6518cd7088a25f42348980837717ec5ce843d08ca25320c0c5fb033e229c09a85fb033e04740f486bf0c620fdc45081bb1161036e09a845b0bf611740cf811d01b60c9c4fc894b028627da06dc1350bf6047444e82c304ee2e2c59b8b85199e006414b829b196a0bb46b7888a804301f4010847101b60bc45e440db88ba116c06d8833108621c442e86f70dd219dc63040db827e117422d80db0ba61a8c003813513be0ac459440db827e036c18f89d081b7036c51289e905620a8417482bb18b205f611980f3149d036e09f813501b60d2c0be81e90d7e18c41fb893e82fb0e5c4ef40db81b607a435f8631184a22e206dc9df11a2025617482ba804301f422e845b004202542e786f70ba6036c41f883710760bc414083eb0b2615ec38c8347191e08c40c08ce081b70bc406d81cb02fa21b40f9886882fb0bc40be82810e32323c37f881881b70bc406d886d10a62f0443440db85e205f41c180db050208e438c8c8f08a606060988598812b008403e845d012a205422d845d033e047440e82f101b605f642c81418b26043a06dc51b05021c6464786ff100e1fa425182770446050204ac825004301f4010847108ba116c2dd819f023a02542ea898b030227fc4fa894f118603cc6778ae10b22036a04ac45b08ba067c08e817d0129067e16b81b0830307dc22d811d02fb0bc40e18b8a823b0b5426a817c812b281c4fd84d50362280c464817d044625540c0809515c500862388020812b29340cf8095020231743764021804201f4135845b08ba0db416b82d50bae16ec1e282f1171e2fd414a84110826047408080ff09f6016400b81210145104e57085a501e62de4111889e88232334203c59319dd0db626a81b102fa2e2c16182c7113d09ae13c802083ef04d41788cce8363135428981cb06da06cc135805b80b606c40fb4279870604d413c8452804301f422d849508ba116c2038a25148600840ea851303960db41a582d7036631640cf806305862be2010c44f11b60b1c111802105aa258c3438a3e80432a1c0108b6e880f117422d840708220b5416b840e8823135437f86bf0c621aec1c183f70822144c0e5834b037a2592208c40f02fb05f468c4407880e144c0e5836d06960b5c0d985eb0032016c135440f8dfe1afc31883f7026a0c9c4514407830a23421e2ca211a2a28f2024c59d00910ea6614829d841a0a721cec2fd16a50e5e1748d0c8413149410443438a4a10b21a0c5250d8d0cae2928340862f149418b40558a4a0152038c52500e1078629281e0862714942b041e38a4a078a0e7c525039d0a7629283c481a3149406842918a4a0c4a090c525024108a6292822881b7149406d423b8a4a08ea13fc525168909962928536830f14940c340478a4a011a0cac52519e9038e29280e28143149405041898a4a35720b0c525075103d6292842a8187149427c4099826a099203ec46f00fa207403e8823013201f4061846708b203d440b822d09fe001207ac465108a21445ed86050e22304c42a409980fa030c07a845910b611c404c40f5818601f407a865102c1045e08b829082c3116440c40f58186116403e86f710ba220427f822d109e118c5a188668133220c43f8beb0e32323c66b884d08c62d0c432407d813201f42f180c308b203d4003899a81eb030c03e809908ca11644cd8b431349026603e80c30312116409a8099027e2cc423289ab087a268204cc4590bc6026400389a08133116409a846708ca0cac07a86bb0d7e0e1431a81610a6a0bec63e81cd000a14744d580991385058607a816111f9062603e8465026a09fc233898f026a0624222407d832a26d40ca829d00fa030c22c813508c609e4195c26519c2283a0cac195053b272c061807d053a26da18fc2a1166d0a7622c8463026a0a740c48ce0853b04d4508827f868631ac132407d818617f422c807d032a09fc5118b43146509fe0ca813504fe287413c8ce084ff111413cc6051a0d06562bb815f000901f622c819500fa2e720cac195144a2d0c51a419581aa062630287110685057e3808bf282a3001409a858881ab04d46708445143d030e06a846501850516159839c818711c406180d502be0c8c0028467028a21044378865109a06546368bda828b16b40a281510e46155441d415190be1c4c41c414588ce2124389883481ab11840af818904f2118c06a814510de20c4426859302a1035606a888284f306240af882504fe2104437886510620fb4175853d188633f20c4c15f0312208c13c859305e217a432e87190a16143430084891a220b14402427990e2220c1cb88808313062414e827d08c611c409882791709) (q (ReplayFast.packedGroup 6 0x152214cc9fb11a221742b682c7010a2a6c2388a9c8453050c4ae40db8bf6047406d82fb18fa084413e86cb09920eac5fb40db8bf6036a0f2c38b045105560aa899a83af0b5411c83b282ab15e40aa85c7098613f4248851b17d628c40958d170e3a0d8c08d8cd10d920a64221849d0a860a9c0a786af07b6075c3a08aa6838715ec2be857912b105ae1da8a5f004100460f281c302d60a841da8011183e0d2c21e827d08710a861448ad105b200461c988a5102625dc042801083cb25c44bc8c3902d711944b74161826a11120a4c22305d901c61c980710516052416b844b06b6001c188414980e209f43b48393029211fc6138311127e297c1b54149854204fc5934071829205841ad8071027e023a0b0c28b07260c44187851b0b262dcc49b41498632158c27a800305ca0b5c1ad81cb0726144c0f983110b26146c5b9830f12bd03d60f28d66812307940b0408f81ea11aa046cb2b02922b72038c45d0c7e0b5c04680910a2616ec1c5808f00e214bc13282ff099215ac603816b043e0bbc5e842a1826a0a82198c5850cd20ff2193c9cd0746254218fc3a313c90c4e4ad82f513b90c460aa897f06220c4a18cc2d704e50c4e40c89a30d9609f42fd8ba90aba0c4c2258c9501b7036c1764313933604fc09a8b48862305544bf8c810bf6268a0efc133051a0ba41a9415592fe11742dd83110626077c4558acb12860c64472826512ae201c0aa899a8633164c28d821f18aa35f20efc45d0a22077c4b6431385e20a04390860716f62062188c45d0a36144420283110b26206418982c31af90c4e4ac82f109550c4622e8511080a2064111821f05e20a04390860716f62274472895903920b5c0f9430f85e20a046168b7a85f3018424741758a3605d2145cacb08e20d2a08ec5fb02390a160ff82ec84773024115c30917f107d60018682827708ec189409f843e03e2009c01303e9002e009800a809f004c566404d80260a12020c0130455008e0098022807f04dc27f8c510e0e328c622828a802b365c2e44013802a004c01f8041013e0be409d831108e20c6404f872f009e013400a801319ba0c3a09dc13b0a510c6617c85fd0623027c01f804119ba13ea187c389077a313c07d822485f3027c0098015027a00fc02082f9069d0676089819c82eb0e9c370817485f317cc27d409f809e01340b24057813e015a10cc2190fe10bde354891485e7087c3fb429385660b2c40942598b520964335883084b319ac16282b31005015e68480570a3a0e041ea83c0842311cc108422f870a003a0efc51b0a06088c0e083a7055e077c370841a801f0acc09c800f05d21c1c37983330cca15341b040f58b16116c1da846505ee0bcc13982ab000a03d41178a3f0b2633bc66a88b104ee2b2c4af422f8b162e54191812b136d053e0d281a70a8903d6002858b05e6300c23f847b08b60ed45ca833104e60e4c2dd84b705ee035c191846307ea107c09a8b05165e2cc401c811505f203d4540802704c206642698d3b166a069c59340f5826a035c5828115083e0be41ee838506ca110c35782ab01d601fc6a4814f069e2ab4316862b0c4e18bc172822f19a2195c651800f0ce62cb422a830f062203d42a68559081614fc12c829304aa127c4a242f9816202d45568d4915010bce25b82f701ae116c2c583b5172a0c8c232846305e6159c2c885a305f2001418c89b7025626ba18cc13509920bf45a88b61098215444e242f988b6162c1de838901ca0aac002827d0992188c26683190ed235f426882f886332e0423f8bf885f3179438e86c90a860a9c1e98217184611fc22642f788b6162c1da8b950646119400288250256207a0e7c2f112f501e603c81cf014500c601884a685e70fbc18c42ed844e03e2173c55d0ac906760ce85b0849b0d9408d861281f32de42398bde819f033c205824d01f108764ba89d713b208744e942bb8a6a1782150c2a113d1067e225819e80fb11cc236807c81c7038c08642b18446229a14ac2770a6502a62bb859316fd01e65f880790151070e2368473038509fe24884c309d1065e1f68196828b13fc0a2426f96c604dc1ec4245826e2d8a08bc6751049007622c801d08ce0c0460482f111fd0076231826f11fa091408b801d0bf60c8c14a890304fe241a14ac35b0556144422c8405052a2494495814311d50a5614a8cf111d10a56111851b05e21212122c467022e11642fe835b003a0c8c14a82b104fe0b544d482450d490ac648389a91129091613f82451352223214ac90313522242122c59b07da16dc5f3871d0e36334413f82d51352221412288b084ff04ac480426f8b82119c2fe416b82d612fc261892682d713cc49141178776045c0b5827f08ce09ba13fc16b03aa0a1c1f0845f184e0d6c03f85fb0556089c17f827f123e048c2b58139027e2cf213fc49303be246a137c287123a24b409c82f90ffa1adc1eb890c82d7045c233816b111e22544498ac5092505ae2338117050e116421187f7064605ac496891f124a24ac56588eb0ad60de45ec836e82d711640b5891d1232246c17b8acb11ce09dc0d4416b87d21fda08bc46704fe0a54233827f050e11641f0838b022e249409c816b112a108c29d813f0ffe0c8c15f826f09b62d640f58541167d05ae09c82870da605aa08bc11704fd0a56143892b05e604e41c387fa84ff) (ReplayFast.packedGroup 6 0x17cc2fa8055091d01160bb8a550316011414e837a808b05dc5c08121031605a406b8b9703422e6c1b28b1301a602f405984a514aa0c04105820d16d601e4061805d036606740d3841f008906ce0138a88834f034c2ff819c834305dc23b412182ee29540a5818b08ce0824181812082f706840d28b6902f62dda0c5c16909ee05a406b854a82ef13dc0b4c22508fe051a0a4cd3502c904ee5c58473180103be077851d0aee062c3f040ef811603bc412851d09fe17040b484bb0982130c439883d0b3e14b428a813b0dea17243878693029104ee2de8003027612220b4c51d0aee13fc2a186e30dc218043468169066505d6360867f000630fc2b883b282d30aac159849b05262b9c29587f681df147427f80ef02d2150c37186011ab620020b4c4c30976147443d81490d1e18046ad880a82930e1425a833d077d03be40882c502d214c2045c817029203bc045817519222072045c8830b2634b438e86c9011621da0bac0ef104905a6261887881df052441180ef102e0e0428e850108ca322c38787070d261b2465183bf0a860cf425d84c1096a218c2f6886a8293205c077814902d2207c32785fb15aa05544148177034e33e20b4c149102e03bc108817502d216ec1c08501102603b45f5871d0d121b241cd808b063601fc4588217075905a60b482bd01da0bac0d1c7ad116105a6001858b02d105d606a8ad502e905260a485d50b9a000c40b81a3034f162c3278818834703bc1c9880b04ee2fe460c8d310e520f9a0bbc5b907021474280864f04fe07043f4417590f2193c42e416985d61eb442a83a3101505261088011902e03bc008814902d20a2c0b9c2f5100105a607687e082930e0428e850101aa129c28987e10b7207040b44011902e05cc06a8149002220ca0a4c0d5094e144c1c082d502ea33940a486e3191e05dc43c84651a2621a443081311b4905de0a1880082eb129c28987e082e703b45f5871d0d92022c4178581116105a613f881e80d7120403541538fda03b443841378e02356a077c3d5102d03b628182230b2603bc0ba864505de03b43fb40ef8986207a076c3051046204c28182230b26191417283c70a06088c2c982a70dca1b04676880081ab17ec41240878afa0bac13b81be810715dc162827719b2136c38683230cae1b0420a8ced01d61b3a035c487004101a60038a28805b165c46a400d801a24fc4d1802d00d213f4035892d1106147c10f84c304ee0b0c6ab406b9ab61c3c364806b0bce1fda035c1a31ab501a652588810a0a06ca006c00d005b09f43b4893f1346002441280f3026a117452d400d805a25ec49f89a307d60fe403489cb0a0a00346cd8135109d0036006884f01e60df416887110c5e054a006c385058a0032034c9cb127e002403485db0e0e328c23180d5104901a62df8265117100b609c802d00d220443fa888104660ad40e0828f0cc63344284406980d200b46468287027e04e4004845d05b62d32034c02d191a0a1c09f813905c201a2016c287027e04e44d18009104a00b415c82dd00d32d342388b4e805b00b40388966805b04e411982b7005a189c1fb402d9946311453482a48013268c016832d07d600240b48069106611441358a7b0d3901a6016832d07060fac0ec81690b0e072c04186bb0d721814668869f0e2232840358401049e0cbc034888281071bfc016406985ae144c0de402d82ee12ec0b48843026a01a466b844513e627f41a6802c80d31afc31883f6805b281425e8a06801305dc0b48009093200b434e806913f6210c035c3eb08a101a6016869d0d0a05dc004849902d205cc24b802b046607640ea85870706020c1f58d0508a2088408c83fd073202d412783690e72183430b8069010e01ac1a2408390ba04dc11b833e805b268c0b4802d1946291c412402d988a328c4fd884306a2139c152400983b6139c0048ca3005a27ec1528842805b00240ed84d902d208cc0bb8587134612442db83eb065a18542d383308013076c0e281c709b205a411981770b0e1b14313865303d2127c0168ca106520c9442e87b3026e0adc12a825101de03b40d380090106182a0edc16903b60fac4bf885d026e0d4411bc6650c0a23e20edc1db02d21b140f48ca110ba095c333835083d3194c11989fb10860adc11b41db82d231141a8884302d231141a88ca314c621720ecc98b134605a40ec855f151e1b120ecc9a3081e1fd20bbc177131506ce1be81a38e2218bc1fb4177934605a40dc86cd0d420cb41f58451104905a64aa895d02d206e43628ca302ed05a64aa895d02d21aec0bbc1e9026a20420b4c95d07f2141c19683830eda1dbc668868919420e6468281a3016a0d9c0bb806b03b205a431b86390c1a186408c808717861a720bbc17712b904661f5832d044204641fe417783b6259a0b4c16903b205da071c1b301c50bb6176847f184d0bb632a83bd0b160ed42dd82d90682049407d82e7003e0cd216cc655076a1a420d9cc6701ae357a0bfc2771001055602d899e81b70b0c5f4405b81b6016c238819e80b7036c16c81550a260b5c1c481cb0366135402d817e82ab0a2c06dc0db02a90b661c9831084530b1c18a85cb184905560aa8228853311c45c04229916228a4203885482ab055406d88d10452000c16a827305310a86261822309fa07740b8820704ea0c3433886c90cb2)))) (q (q (ReplayFast.packedGroup 6 0x8c00a80a5007d00562fd8023002a01ec4114015812202e40448023000611942bb82b309fe17243878707197e1b24622810301a2005423382e9056601044c781971321010617484ff0b7a08bc1ea881d11ea26944c180f10a6a0ddc0c4823113620e3c2cf81ad18a6063c02040d189c230c41468133103902e62618034807f200449e857709fe0ba4078803f0bb102961da82ad0afa09dc11980b909fe172438780a50e1902e611982770afa0ab41da82e9136a04e468786630cc20296668865704a603ac20a832306f200d2048c0230bf6024405281c104460acc2bb83330e0e311461881df1039029617487e1007e22ba048c8b703820abc11181df1045008e01185fb12f200142bb846712e225ac38188128113178c003802312da178c00385fb000a26840a2899a80f70ba401185fb08fe17cc09f83711655011e15982e9032e0fb420e870719cd005627f8014804711c42f9847f00f6152c23f807b0bf6008c2338465011217bc2de8003008e346c2f984710b05022600286490786133c2ab868080f701ec232871480f717cc2fd85ef08ca09b407081870545008e23f8299004609f202ec1ab0429008e04880890be60e8400184710bf616f42f78465008e008c1e58d1b0b06035c1ff8106804717bc0c380030b7a011c232846708f617cc1d084710bf6073403d829b03a22fc4113802304060c746d484ef036a237c0fb81ff18720172048c5f3011211c42f78091000616f40238d4a81230f2c12d8b80811317cc11c82a9015a000c2de808908ce2fc2044c34f01a2022202cc10100b203fc00b8093149a046c6278389076a16ec219848f0dae0e7c1f088130556024409080a50fee16d4400823301722092090c1010c9a10a40328c228237116c0b5400f801e1fa208cc50906b21b1202bc8b1001a236a029c9eb14522594174813302f900d64dd8119137e00d44de80530aee015c4d38467135e33144c94057823211944df4035806a261408c89bf08ca17ec1dc8c81134e0ed44ce893904fa10f42124035823226fc08d859f0a5a119423385fb135e269c4c9838300ae00d447b86bb192a097c4b9411b842226e426484c1184611fc5cf4119823604644de857702bd046608c881e823724e4187881e8233164c4dd828b19de22c2008c27d04220042089c4c30861041616f813a819335d4290404f8292031c32a803b02ca013c23f80ef0422032207dca43001a2922064c0c90caa0e3402a85c30b56163c4a940ef81de11fc32a803b009e052406380fb01fb08445fc40fb81f603e4108814d09ae15ba07dc211028d03be23f861f02ca02ec1088433032102de20a808387e210da039c30b17f1019643d86d4809b0ac44a9404b9a4236d428880728013002450140338042123a007c7f100961fd400784670fcd003e032804b0fea0eec0c0859f00961fd41da88b107721fcc261881d070a0eec02587f508b21704077800f01060f4c3f18801030e013405b85f304f60f2c01982ab075e0ec205bcc9500f1019602584650fe9012e3f8804b0fe619b428d84591162164c5f5812b098628c41248065064610ec40082ab081207c2025c8b10af2116440e87f101f6188c458858b0a361c94393839317d604ac2618a311a2e1c74191811b06c61b245ca85430a8a053c3f580b7196e012a07dc8b1087628c207bc0ed10e9034e43680ed0fd9033e076884a8167087c07e40af82aa2ffc4cd4055812a16ec1c980b30a2614e4253858b019e034c05081eb03da03dc5d0834901821954141854f02ca0cec08f899b026a2abc59f8b3916aa2b645a38b5d160e02bc1b1805481ef2e84059851301a6033c253858b072619542a78bb881a702cc289853905ae04fc0a380cf8166144c253858b012a297c5d040a38b1602542dd832b01460dcc17340bf876a123a059c0b300fe2e8405f80950d86025456882ed005d02fe5d080b3027e02141c980bf0caa0cec45886d102a9030e04e84b0817f025405ec61f05b102ce1c98bc48147025407d8101003e0fcc3754095988e2b2c0b182d50022020404a88bf139e021436f813f150634845994095812a004462382d5012f04fc12240958102090c62b80810022311c16a816313fe1b7c04a408d862e025c060848e81032b2c0408011188e0b5409f826f115d0206565822301f2132c0638ba08023058c40a8c4700062b2c410801105aa119c09f81e7073a054c135813901da0f6203cc22701f21fdc1798218807f0afc01f405d8c7a0bda02ac113019d01160468b868073161408c402b9602092c5fc400180020284015847f14e100ae0008a55014100060b484f7166605a40bb814b04ba05dc5c08a550296062c0b48045018602f45bb8001172e01740158055084e11aa015ca5500ba069405e80b301ae2c4c01c8b9b091e17440408b690056093432180790601020627684eb04c6078c171400182ee062c05e8b77034a02cc0b480d71626044c06980bf1852028c0fe820b00362dac23a8b9b00022e4c04080f7083e12840828625031900061af826900021902061c463079e05dc5c0816901ae2c4c1e48b9708ce0eec5c980c3084211dc5cd40c386ba05dc0b480d71626044c069814b0556062c09a8a89146a1ed405a819d16d6082c0bd8913091a1bf203cc1fd0416059c5b54045824205dc52a814b031605a41d4804500bb) (ReplayFast.packedGroup 6 0x297c05f405394c2091c12786e717561bec0318b1d0b5d00e600e800d0012021c00380030b2604ec16382c3007206c4087889a80730024003801d0b26043c01c401d806a0024043800702aa014a006c0350012021c003800d003a014e4bf8279009b200417a8828803b001c00e8141001100760068009010e007401cc0870012001c01c83e9128100e600483b7000d007640082f5104d00360068815001a001c01a815505ae00240438003011203e41db804c801b00d40aa82d70012021c001800d00aa046c04480f9003a188c11180911161003616b8009011e021c01a8801000e05541c182d705560024283832d001a1aec35c860519a21a2434f81fb0e3e30dc0dc83991a0a00e45f5872706ce131c05a852707bd003601a80070dfe0552004c087000e000c004800d08b60a22006c00d104a259416180528013001c0438035104a003409a8003033e015c4b28277134603cc07d8af708ba00241118228806b00940438070804b021c003800300d600942c5803502aa017c006896504ee2c5c412405f810e017c400806b000609dc0088bf880bf001c012858b006a2dd40aa403580d6001c001803517fe204a01ac003000e021c0358025006a144c29c82ab0b16017c03480af02e501a60018007010e01ac01280350a2614e4155858b00be15d404b880104660fac17585930ab5017e00689a313d625943108824806b021c001800700d600942c5869915de017c01a8c0e80bf0f4c034800900be273c1d18952806b0f4c034832d0069017e004832701660292012c003004a021c02f8a4d0bbe300c0808a5f00c20f2427d405f800601ac245805e81670bac3d68326814b2f8c4a0406992fe268c18980691286276c0a188ba80d30bac1ca81a280bf000c601802515de01ac0018bb30006129c2898087134602bc03440258006300c03583b5004a02dc20b4025876a000c03584a70a26177460180870866028c23e805f00c2049c06583c9081a0092048c32d0b0a146c2c984c3178218a418480c8811f03dc4584007800e021e001802384220252003c023010e01c44cd80070a8d01c6001845b076a309c017848e800f034c047800302760b6c003845d00e1001e06982f101220a0451e80070d7a235a048c71d0e4233443038b7b12be258452e894e811f023c44f82c30fd9023e16382c1100100be001845b15aa00bc05e82ec80470844001819f0045021e23e8003010b01ac5d0407181222e82011c003012a0a24042807100460154500830f129d008e011887080e3000c36b82db00e22072042c99b01f60c7c4b0407f82520be2034c8070fd2215408c885880b7019436c402380462022016c227013d008e4cd83a31059007600380f3076e27fc0688277010a2bd436e8a7e800f22844068953030a2582001c003002a001c238826b027e11fc59940078006001c00a802305ae0b5400e8a2d12ba23440a18068803b000c00a89c9010e000c06a80230b9a174416b82d5076a016c01682230556079431f801d00fe09043238cb2810f000c06a80230b9a174416b82d5076a016c00a802d044611c404380a5011e10cc36d85f901b204f426580750369029630f82ec810f005425b846a805b11c400a88db026a236c451857d04ee188c458802d03ca232c1c2808706462e54235408789860de406486c50aa6328c22a405b8006035401182d7002a016c4708a07030a290a02dc00301aa008c16a82d708e2005402d82230d6a1a2c04280a51511016e0018023002a0b5c45c40238006005402d828b11720054001800701aa11c4011808700b60a2c11c80e905ca02cc311856d058e02e45468a028173088c11c85bb09860a840ee8171040e09d4186866f03ae16442cb8195130102ce514897f11a20b1c150405b8006001c011805b0006035400a80070046021c23885bb076a162c4d480b30ace3294195876904fa0d04265864d177e13445cf40b39352162c07281d3017a07bc30185f9099612ca011c4710006035400a802313520d6c4708a07058e02140598967098a09dc166816f0306074c54b40b38006035400a8471004626a4470835b140e0214163856d153500b62bc88e102462254059851f0646044c5ca802c814b29ac549408787260d6c1884003800620842388087159609f4052827701d6036a052c471010e2b2c001893a810f029445a800388e203ac0528003010e0bac14088b10986188c38d859301c205d405c40e185d60a0445886230b26038433d8231046a22aa043c00308e203ac565851305d600d430d84c303e6021c0e488e2800711c407580031596144c07882bd0ac6144c0e584f505ca07cc01a40f1902603c4187894481e3186c47681c905e207ca001c0a51162000c17880b8800711c407580a51162130c3118593000609cc178828109561c7438d81f5056233440eb8a5d117503ae05284710ba203ac1458405114a03ac14580a5116a0bac075828b055602941408719191e197c3f082eb0d2e22ba075c0eb000a03c4497830f102503c615582f5092624da075c5cd014a11c42c080d105e2038605c88b081a3228432587f0817312ac14a81a8814b00142c98cef01d9012e6da860900950246027812d07ea297c32a819f17660cdc00d86f91b6a051a044c2d714d601ee1088ba0808300542fe403f8ad20412011c3e3002b00142fd84710112)) (q (ReplayFast.packedGroup 6 0x1145948a5102b6028455b40218be60bf200ec02308fe006e001813a802b005400e876902fe05441e14015801e005401e400f801e119c17d80050042009c00d86050e2232ea00dc01b0fee02640b080071215009e00d88f48043006c013401f800a088c008401b802e00140fe809f076a05e40108ba08013002409d400d801a061c00f4009803600a416582c90fda1fd42c982f10d621a9c63d800880530b2c00d82c50526200424483a102620b9401783a105ca12240988029136e164c016402987420b942448131193e00a43838c1319fa21e2014c3a105ca12240988ca306423384014885c805f045c01689b710f2219c3848c12805b17a4653871919be21a200dc2c505260b2c40082b309360aac00d801508ce01dc26a816d04221fdc5698bb5174208040bc80f8801b005c00640258056204c0128825005a15dc40984651036205c023881c805b00b42338824805b204c012c2b305d602a4410401b85f6003e002801500360aec2ae821108ca119c63e800f0b7a038c1da8d5f007e00642d9847d024a1324063858d079a05642e2400f802a006c15d8039042231f42328467007e00141da8019008200bc018800f006e1304012400f801e010c033802c808704e46854041808226944c8899b00ce26c2020cd8f12ea13fc260821d14e608b44c7401b802a11941da821108ce006c0208715096100fe00a8465007e010200dc01b014e008201cc467002a159c01c80ad0086012c11f8048809702741c84049839a14d42cf805d18e9010e01c8567015a073429a84670b3e34c4634823f1b56085201cc5a1002a159c233803900861cb434a404382f2005402180f9042208ea021cd310422316c00a8ba080831a5468f815c807300e422482a8807f168438a801708ce0844258809d174100a601488790a0a014411c82d3095213741d98986807b000c011813a807307345f840038006096201bc0030de100d600180dc8067000c0834031800626d2017c003135500b600189d48057000c41140298006220a013c00311f900960018a2a8047000c16e401f80060b8a003c0030082001a00dcc29014e123a00cc267013a123a003c00308c601f40038ba108fa11e400d801901be035c0a64019803604ec5d0809d006e006409f8271083e2c8460f84b115a6306408a829f01620d9400f806f013610641a48519027a00ac580851517f20334014819d176a318c0118bb300860a42011c1150886332c088401f883e053455181af0c3e049401383f500a2031c13080f90332066c0c98bb480372e84055801a803b000c340401b97ea030a003c003000e01f4000c0010321001e001807d17421194001811f01de0d0c0038bba8023000c45b8011117222d427f801b115a22bc62084631151006e001801b0023007400a8010803b000c00e801505f6344c2328c7d0df2119c03e88ad11660d5c18388a8803b0054006401b917222dc22088ae802f000c0204011916a00b4443400f8006270a006c003007d002600787e4800f0ba40e74003842200240038003012a200400680110a221b5c6138a5f08ce119423e82830caa00ec1c6804b01ea07b4269823d00b500460068479001a001c32a8003012a00240088a5f08ce0cec0114011801a000c04a802e801b001c00185bb0022009400683b518de183c275808c801b004401280030b7600342758513076a0232006c009004a001c2338011003e119400e800d00da000c2dd803103c2024c2fb852d0036005c1a784c900ca0ce408483fa80630314560848e804b00440018009000e025440086d7184e070c155805908ce119401280bf08ea0e945d940118006001c008801d0a22300c36b8c270aba1be45fa865b09e2178200ec3b50006025400e8a4d0012001c019846715de008a00ec003012a001c1da8ad50b160a242338033052e018401880a31abd0046001800d002200741da858b082e10540418032803b004400680030012001c00e8aef08ea119c01140258012266c42281551052214409c83ed070a08cc2cb84e480472ecc00fc859011625fa00ec003017d00460018c2700220dd42474011800618fc6138511001a0024003809500220074232810a803b000c27d80031806157428880070b760dec1d482ba802309f423a8465025e043423a846507ca0f4c00f81f9066e196c0bf8bb106fe265c032884510a2012442b400d800602540048433017e003436b8c27085e03fc00b803d02fe055a006c0070006119c05f83b5003a000c04a80bf086603fc00b803d09f50026002800d000e000c0088025133600241a585130422129c2ae803500460aea01ac003001208441a583b5006a123c02781790c9a16aa01ac47d1741008e33e83c3126e0b9410940098022000c0118008804b000c22d80810511004600680070006067c1428c95076a119c2ae80110e2e06ec6af8c0300e200bc00ec07f014500460038003001a067c142811d03760f0c5e3400d8422000c5ff8003012a00140cf8ba1009e29ac326847d0b55002616d82050275001e0438007001200340088b751002000c36b85110b260e8c40982d700f2079421f80cf0fcd0046006845d006a0024043800302aa02bc026400d803a021c01c800d004a00d40048007000601540bf813b1002070c008859300a50156043827c8023004457a4025806a009404380030236) (q (ReplayFast.packedGroup 3 0x34c40394007801a001c0008715042212c2001c0010022030404d8c5b002a01bc001863b001600d40094011800204fc00d82110002053414b8c0901f208ac07c828305a6007a006c479000209c41088011027e00641aa80bb014201d41e881cd0d66316c0a6813d052e039c00a8a6b006616ac00682cf041d00061088ba1000e347c000401b802a29aa008c47d0109003e007813e801300140158025001e209400b8009004a03b409b880105a6004200ac017003609f400a80fc8037005c169807b003606dc06381250435006e03d821108fa001401d865509a616aa001c13f0046006c00e8003004a00842568433095e) (ReplayFast.packedGroup 0 0x24002801700f600040078003024a059406380f90002084400385f10276))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19647 : (runProg 6 (evenMask 217) (s19647,get4 s19647 0) p19647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h27 h32 h46 h60 h64 h78 h91 h96 h109 h111 h112 h114 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s19647 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1135,(R Z5686 u109 109),Z1135,Z1135⟩,⟨(R Z2161 u46 46),(R (R Z7765 u46 46) u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3331⟩,⟨⟨Z242,(R (R Z4900 u78 78) u120 120),Z242,Z242⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z6764 u16 16),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R u112 Z2491 112),Z3642⟩,⟨⟨(R Z492 u78 78),(R Z5229 u114 114),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R Z7169 u46 46) u64 64),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,(R u53 Z2756 53),Z3862⟩,⟨⟨(R Z915 u114 114),(R (R Z5445 u27 27) u91 91),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u53 Z1874 53),(R (R Z7440 u16 16) u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2952 57),(R (R Z4350 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1192,(R (R Z5764 u109 109) u120 120),Z1192,Z1192⟩,⟨Z2198,(R Z7848 u64 64),Z2198,Z2198⟩,Z3420⟩,⟨⟨(R Z328 u79 79),(R Z5084 u120 120),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1495,(R Z6879 u46 46),Z1495,Z1495⟩,Z2613,Z3713⟩,⟨⟨(R u68 Z580 68),(R Z5298 u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1700 65),(R (R Z7289 u46 46) u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2817 53),Z3886⟩,⟨⟨(R u4 Z984 4),(R (R Z5471 u27 27) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1957,(R (R (R Z7485 u16 16) u46 46) u64 64),Z1957,Z1957⟩,(R u121 Z3037 121),Z4506⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4847 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1280 121),(R (R Z5828 u109 109) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u60 Z2258 60),Z3503⟩,⟨⟨(R u68 Z371 68),Z5113,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1511 32),(R Z6958 u64 64),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u60 Z2671 60),Z3756⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z5328,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1777,(R Z7342 u64 64),Z1777,Z1777⟩,Z2878,Z4151⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z5499 u27 27) u91 91) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2001 u47 47),(R Z7642 u64 64),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3158,(R (R Z4634 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4870 u78 78) u114 114),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1329,(R Z6529 u64 64),Z1329,Z1329⟩,(R (R Z2399 u78 78) u109 109),Z3593⟩,⟨⟨(R u65 Z427 65),(R Z5189 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1551 u78 78),(R (R Z7081 u16 16) u64 64),(R Z1551 u78 78),(R Z1551 u78 78)⟩,(R u53 Z2729 53),Z3826⟩,⟨⟨(R (R (R u15 Z729 15) u16 16) u47 47),(R (R Z5393 u109 109) u120 120),(R (R (R u15 Z729 15) u16 16) u47 47),(R (R (R u15 Z729 15) u16 16) u47 47)⟩,⟨(R u4 Z1831 4),(R Z7393 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2933 121),(R (R Z4254 u27 27) u91 91)⟩,⟨⟨Z1101,(R Z5551 u109 109),Z1101,Z1101⟩,⟨(R u112 Z2058 112),(R Z7687 u64 64),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3209,(R (R (R Z4753 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4791 u78 78) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1169,Z5707,Z1169,Z1169⟩,⟨Z2174,(R (R Z7793 u46 46) u64 64),Z2174,Z2174⟩,Z3341⟩,⟨⟨Z250,Z5061,Z250,Z250⟩,⟨Z1469,(R (R Z6789 u16 16) u46 46),Z1469,Z1469⟩,(R u112 Z2496 112),Z3675⟩,⟨⟨(R Z543 u91 91),(R Z5254 u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1611 32),(R Z7187 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u53 Z2760 53),Z3874⟩,⟨⟨(R Z938 u27 27),(R (R Z5452 u27 27) u91 91),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1891 53),(R (R Z7449 u16 16) u46 46),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2956 57),(R (R (R Z4356 u27 27) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4816 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1231 u120 120),(R Z5778 u114 114),(R Z1231 u120 120),(R Z1231 u120 120)⟩,Z2224,Z3452⟩,⟨⟨(R Z333 u79 79),(R (R Z5091 u27 27) u91 91),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1499,(R Z6902 u16 16),Z1499,Z1499⟩,Z2639,Z3725⟩,⟨⟨(R u68 Z587 68),(R Z5308 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1724,(R Z7297 u16 16),Z1724,Z1724⟩,(R u53 Z2821 53),(R Z3982 u78 78)⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5477 u27 27) u91 91) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1966,(R Z7518 u46 46),Z1966,Z1966⟩,(R u60 Z3072 60),Z4551⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4851 u78 78) u109 109),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1299,(R (R Z5859 u114 114) u120 120),Z1299,Z1299⟩,(R u112 Z2275 112),Z3530⟩,⟨⟨(R u68 Z378 68),Z5137,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1515 32),(R Z7008 u64 64),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R (R (R Z2713 u114 114) u120 120) u124 124),Z3778⟩,⟨⟨Z658,Z5339,Z658,Z658⟩,⟨Z1789,(R Z7352 u64 64),Z1789,Z1789⟩,(R Z2885 u64 64),Z4190⟩,⟨⟨(R u117 Z1053 117),(R (R (R Z5505 u27 27) u91 91) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u111 Z2012 111),Z7647,(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R (R Z3182 u46 46) u64 64),(R (R Z4678 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4877 u78 78) u109 109) u114 114),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1335,(R Z6674 u46 46),Z1335,Z1335⟩,(R u111 Z2444 111),Z3613⟩,⟨⟨Z436,(R Z5204 u120 120),Z436,Z436⟩,⟨(R u32 (R u15 Z1556 15) 32),Z7112,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,(R u53 Z2736 53),Z3830⟩,⟨⟨(R u1 Z817 1),Z5417,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1838 4),(R (R Z7407 u16 16) u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 Z2940 121),(R Z4291 u114 114)⟩,⟨⟨Z1114,(R Z5565 u109 109),Z1114,Z1114⟩,⟨(R u57 Z2086 57),(R Z7693 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3234 u47 47) u64 64),(R Z4758 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4798 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1178,Z5716,Z1178,Z1178⟩,⟨Z2180,(R Z7817 u64 64),Z2180,Z2180⟩,Z3355⟩,⟨⟨(R Z275 u78 78),(R Z5069 u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1473,Z6823,Z1473,Z1473⟩,(R u57 (R u53 Z2512 53) 57),Z3683⟩,⟨⟨(R u4 Z548 4),Z5275,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z7193 u16 16),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,(R u117 Z2787 117),Z3878⟩,⟨⟨(R Z964 u91 91),(R (R (R Z5456 u27 27) u91 91) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1919 u109 109),(R (R Z7467 u16 16) u64 64),(R Z1919 u109 109),(R Z1919 u109 109)⟩,Z2999,Z4382⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4824 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1235,(R (R Z5790 u109 109) u114 114),Z1235,Z1235⟩,(R u111 Z2232 111),Z3458⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5096 u27 27) u91 91) u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1503 32),(R Z6931 u64 64),(R u32 Z1503 32),(R u32 Z1503 32)⟩,Z2658,Z3730⟩,⟨⟨Z599,(R (R Z5316 u27 27) u91 91),Z599,Z599⟩,⟨Z1749,(R Z7302 u16 16),Z1749,Z1749⟩,(R u117 Z2845 117),(R Z3994 u78 78)⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5483 u27 27) u91 91) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1972,(R Z7617 u64 64),Z1972,Z1972⟩,(R (R u60 Z3078 60) u64 64),Z4586⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4859 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1310,(R Z6312 u16 16),Z1310,Z1310⟩,(R (R Z2318 u46 46) u47 47),Z3557⟩,⟨⟨(R u1 Z395 1),Z5156,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1519,(R Z7030 u64 64),Z1519,Z1519⟩,(R (R Z2717 u120 120) u124 124),Z3784⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z5357 u114 114),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1814,(R Z7366 u46 46),Z1814,Z1814⟩,(R u57 Z2920 57),Z4214⟩,⟨⟨(R u117 Z1067 117),Z5531,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u111 Z2023 111),(R Z7656 u46 46),(R u111 Z2023 111),(R u111 Z2023 111)⟩,Z3199,(R Z4694 u120 120)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4882 u78 78) u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1339,(R (R Z6700 u46 46) u64 64),Z1339,Z1339⟩,(R u112 (R u111 Z2483 111) 112),Z3617⟩,⟨⟨Z453,(R (R Z5212 u27 27) u91 91),Z453,Z453⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z7124 u46 46),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,(R u117 Z2744 117),Z3837⟩,⟨⟨Z864,(R (R (R Z5423 u27 27) u91 91) u109 109),Z864,Z864⟩,⟨(R u68 Z1854 68),(R Z7425 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2944 121),(R (R Z4314 u27 27) u91 91)⟩,⟨⟨Z1123,Z5654,Z1123,Z1123⟩,⟨(R u121 Z2117 121),(R Z7717 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u111 Z3245 111),(R (R Z4764 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4803 u27 27) u78 78) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1184 32),(R Z5749 u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2186,(R (R Z7839 u46 46) u64 64),Z2186,Z2186⟩,Z3375⟩,⟨⟨Z281,Z5074,Z281,Z281⟩,⟨Z1479,Z6830,Z1479,Z1479⟩,Z2576,Z3691⟩,⟨⟨(R u4 Z561 4),(R (R Z5286 u109 109) u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1689 65),(R Z7237 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2807 53),Z3882⟩,⟨⟨Z970,(R (R Z5463 u27 27) u91 91),Z970,Z970⟩,⟨(R Z1945 u46 46),(R (R Z7478 u16 16) u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z3010 57),Z4478⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4840 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 Z1268 121),Z5816,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2239,Z3491⟩,⟨⟨(R u68 Z361 68),(R (R Z5101 u27 27) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1507,(R Z6937 u16 16),Z1507,Z1507⟩,Z2665,Z3737⟩,⟨⟨(R u15 Z615 15),(R (R (R Z5321 u27 27) u91 91) u114 114),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1763 u114 114),(R Z7316 u46 46),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R Z2857 u120 120),(R Z4047 u78 78)⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5494 u27 27) u91 91) u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1976,Z7633,Z1976,Z1976⟩,(R u57 (R u53 Z3123 53) 57),(R Z4598 u114 114)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4864 u78 78) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1320,Z6454,Z1320,Z1320⟩,(R u112 Z2385 112),Z3568⟩,⟨⟨(R u65 Z418 65),(R Z5170 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1544,(R Z7064 u46 46),Z1544,Z1544⟩,(R u53 Z2725 53),Z3791⟩,⟨⟨(R u15 Z717 15),(R Z5376 u114 114),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1818,(R Z7384 u46 46),Z1818,Z1818⟩,(R u57 Z2928 57),Z4234⟩,⟨⟨Z1082,(R Z5543 u109 109),Z1082,Z1082⟩,⟨Z2042,(R Z7672 u64 64),Z2042,Z2042⟩,Z3205,Z4729⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4893 u78 78) u114 114),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R Z6733 u16 16),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,(R u112 (R u111 Z2487 111) 112),Z3632⟩,⟨⟨Z464,(R (R Z5217 u27 27) u91 91),Z464,Z464⟩,⟨(R u15 Z1573 15),(R Z7136 u64 64),(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u117 Z2752 117),Z3858⟩,⟨⟨Z901,(R (R Z5429 u27 27) u91 91),Z901,Z901⟩,⟨(R u68 Z1863 68),(R (R Z7433 u16 16) u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u60 (R u57 Z2948 57) 60),(R (R Z4334 u27 27) u91 91)⟩,⟨⟨Z1127,(R Z5668 u120 120),Z1127,Z1127⟩,⟨Z2140,(R (R Z7729 u46 46) u64 64),Z2140,Z2140⟩,Z3259,(R (R Z4776 u78 78) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4785 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1151,(R Z5697 u114 114),Z1151,Z1151⟩,⟨Z2164,(R Z7781 u64 64),Z2164,Z2164⟩,Z3333⟩,⟨⟨Z243,(R Z4903 u78 78),Z243,Z243⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z6775 u46 46),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,(R u112 Z2492 112),Z3644⟩,⟨⟨Z493,(R Z5231 u120 120),Z493,Z493⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z7172 u64 64),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,(R u53 Z2757 53),Z3866⟩,⟨⟨(R Z916 u114 114),(R (R (R Z5446 u27 27) u91 91) u109 109),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u53 Z1879 53),(R Z7442 u16 16),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2953 57),(R (R (R Z4353 u27 27) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u32 Z1197 32),(R Z5766 u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2210 u47 47),(R (R Z7851 u46 46) u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3422⟩,⟨⟨(R Z329 u79 79),Z5087,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1496,(R (R Z6880 u46 46) u64 64),Z1496,Z1496⟩,Z2623,Z3715⟩,⟨⟨(R u68 Z581 68),(R (R Z5299 u114 114) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1712,(R Z7292 u64 64),Z1712,Z1712⟩,(R u53 Z2818 53),(R Z3943 u109 109)⟩,⟨⟨(R u4 Z986 4),(R (R Z5472 u27 27) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1961,(R (R Z7488 u16 16) u64 64),Z1961,Z1961⟩,(R u121 Z3039 121),(R Z4530 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4848 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1288,(R (R Z5834 u109 109) u120 120),Z1288,Z1288⟩,(R Z2264 u48 48),Z3505⟩,⟨⟨(R u68 Z372 68),(R Z5130 u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1512 32),(R Z6970 u64 64),(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R u60 Z2677 60),Z3763⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5330,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1782,Z7343,Z1782,Z1782⟩,(R Z2880 u64 64),(R Z4166 u114 114)⟩,⟨⟨(R u53 Z1038 53),(R (R Z5501 u27 27) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2003 u47 47),Z7644,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R (R Z3179 u46 46) u64 64),(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4871 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1331,(R Z6530 u64 64),Z1331,Z1331⟩,(R u112 (R u111 Z2432 111) 112),Z3594⟩,⟨⟨(R u65 Z428 65),(R (R Z5193 u27 27) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1552 u78 78) u96 96),Z7085,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u53 Z2731 53),Z3827⟩,⟨⟨(R (R (R u15 Z730 15) u16 16) u47 47),(R Z5396 u109 109),(R (R (R u15 Z730 15) u16 16) u47 47),(R (R (R u15 Z730 15) u16 16) u47 47)⟩,⟨(R u4 Z1833 4),(R (R Z7394 u46 46) u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2934 121),Z4258⟩,⟨⟨Z1107,(R (R Z5560 u109 109) u114 114),Z1107,Z1107⟩,⟨(R u112 Z2065 112),Z7688,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3211,(R Z4754 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4793 u78 78) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1172,Z5708,Z1172,Z1172⟩,⟨Z2176,(R Z7796 u64 64),Z2176,Z2176⟩,Z3351⟩,⟨⟨Z251,Z5063,Z251,Z251⟩,⟨Z1470,(R (R Z6792 u16 16) u64 64),Z1470,Z1470⟩,(R u112 Z2498 112),Z3677⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z5259,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u32 Z1617 32),(R Z7190 u16 16),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u53 Z2761 53),Z3875⟩,⟨⟨(R Z941 u27 27),(R (R Z5453 u27 27) u91 91),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1900 117),(R (R Z7452 u16 16) u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2978 121),(R (R Z4362 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4817 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5781,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R u111 Z2226 111),Z3454⟩,⟨⟨Z334,(R (R Z5092 u27 27) u91 91),Z334,Z334⟩,⟨Z1500,(R Z6916 u64 64),Z1500,Z1500⟩,Z2647,Z3726⟩,⟨⟨(R u68 Z589 68),(R Z5309 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1726,(R Z7298 u16 16),Z1726,Z1726⟩,(R u53 Z2822 53),(R Z3984 u78 78)⟩,⟨⟨(R u68 Z1002 68),(R (R Z5479 u27 27) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1968,(R Z7521 u64 64),Z1968,Z1968⟩,(R (R u60 Z3073 60) u64 64),(R Z4566 u114 114)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4855 u78 78) u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1300,(R Z5871 u120 120),Z1300,Z1300⟩,(R u112 Z2281 112),Z3531⟩,⟨⟨(R u68 Z379 68),Z5147,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1516 32),(R Z7015 u64 64),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R (R (R Z2714 u114 114) u120 120) u124 124),Z3780⟩,⟨⟨Z660,Z5353,Z660,Z660⟩,⟨Z1790,Z7353,Z1790,Z1790⟩,(R u57 Z2914 57),(R (R Z4194 u27 27) u91 91)⟩,⟨⟨(R u117 Z1058 117),(R (R Z5508 u27 27) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u111 Z2014 111),(R Z7648 u46 46),(R u111 Z2014 111),(R u111 Z2014 111)⟩,Z3196,(R Z4686 u114 114)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4878 u78 78) u109 109),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1336,(R Z6686 u64 64),Z1336,Z1336⟩,(R u111 (R (R Z2453 u79 79) u109 109) 111),Z3614⟩,⟨⟨Z440,Z5207,Z440,Z440⟩,⟨(R u32 Z1557 32),(R Z7114 u46 46),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u117 Z2737 117),Z3831⟩,⟨⟨(R u1 Z819 1),(R (R Z5420 u27 27) u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u68 Z1848 68),(R (R Z7419 u16 16) u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2941 121),(R Z4298 u120 120)⟩,⟨⟨Z1116,(R Z5576 u114 114),Z1116,Z1116⟩,⟨(R u57 Z2089 57),(R Z7701 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3235 u47 47) u64 64),(R Z4759 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1179,(R Z5727 u109 109),Z1179,Z1179⟩,⟨Z2183,(R Z7826 u64 64),Z2183,Z2183⟩,Z3357⟩,⟨⟨(R Z276 u78 78),Z5071,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1474,(R Z6825 u46 46),Z1474,Z1474⟩,(R u57 (R u53 Z2518 53) 57),Z3684⟩,⟨⟨(R u4 Z554 4),(R Z5277 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z7198 u16 16) u46 46),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,(R u117 Z2788 117),Z3879⟩,⟨⟨(R Z967 u91 91),(R (R (R Z5458 u27 27) u91 91) u114 114),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1924,(R (R Z7470 u16 16) u46 46),Z1924,Z1924⟩,(R u60 (R u57 Z3000 57) 60),(R Z4398 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4825 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u57 Z1242 57),(R Z5794 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u111 Z2233 111),Z3465⟩,⟨⟨(R u4 Z346 4),(R (R Z5097 u27 27) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1504 32),(R Z6934 u16 16),(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2659,Z3732⟩,⟨⟨(R u15 Z602 15),(R (R Z5317 u27 27) u91 91),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1760,(R (R Z7303 u16 16) u46 46),Z1760,Z1760⟩,(R u117 Z2846 117),(R Z4002 u78 78)⟩,⟨⟨(R u68 Z1010 68),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1973,(R Z7622 u64 64),Z1973,Z1973⟩,(R u57 (R u53 Z3110 53) 57),Z4587⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4860 u78 78) u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1311,(R (R Z6334 u16 16) u46 46),Z1311,Z1311⟩,(R (R Z2319 u46 46) u47 47),Z3563⟩,⟨⟨(R u1 Z398 1),(R Z5161 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1531,(R (R Z7033 u46 46) u64 64),Z1531,Z1531⟩,(R (R (R Z2718 u114 114) u120 120) u124 124),Z3786⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z5359 u120 120),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1815,(R Z7369 u64 64),Z1815,Z1815⟩,(R u57 Z2921 57),Z4218⟩,⟨⟨(R u117 Z1069 117),Z5532,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2030,(R Z7659 u64 64),Z2030,Z2030⟩,Z3200,Z4702⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4889 u78 78) u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1340,(R Z6709 u64 64),Z1340,Z1340⟩,(R u112 (R u111 Z2484 111) 112),Z3618⟩,⟨⟨Z459,(R (R Z5213 u27 27) u91 91),Z459,Z459⟩,⟨(R u15 Z1567 15),Z7126,(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R u117 Z2745 117),Z3840⟩,⟨⟨Z879,(R (R (R Z5425 u27 27) u91 91) u114 114),Z879,Z879⟩,⟨(R u68 Z1857 68),(R Z7426 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2945 121),(R (R Z4322 u27 27) u91 91)⟩,⟨⟨Z1124,Z5662,Z1124,Z1124⟩,⟨(R u121 Z2119 121),(R Z7723 u46 46),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u111 Z3247 111),(R Z4766 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1186,Z5752,Z1186,Z1186⟩,⟨Z2187,(R Z7842 u64 64),Z2187,Z2187⟩,Z3412⟩,⟨⟨(R u15 Z289 15),Z5076,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1481,(R Z6844 u46 46),Z1481,Z1481⟩,Z2581,Z3696⟩,⟨⟨(R u4 Z566 4),(R (R Z5288 u109 109) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1692 65),(R Z7264 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2808 53),Z3883⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5465 u27 27) u91 91) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1948 u46 46),(R (R Z7479 u16 16) u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z3011 57),(R Z4482 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4841 u78 78) u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 Z1270 121),(R (R Z5823 u109 109) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2242,Z3493⟩,⟨⟨(R u68 Z365 68),Z5105,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1508,(R (R Z6942 u16 16) u46 46),Z1508,Z1508⟩,Z2666,Z3738⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z5323 u27 27) u91 91) u120 120),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1764 u114 114),Z7333,(R Z1764 u114 114),(R Z1764 u114 114)⟩,Z2865,Z4122⟩,⟨⟨(R u68 Z1016 68),(R (R (R (R Z5495 u27 27) u91 91) u114 114) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1977,Z7634,Z1977,Z1977⟩,(R u121 (R u117 Z3136 117) 121),(R Z4606 u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4866 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1325,Z6456,Z1325,Z1325⟩,(R u112 Z2386 112),Z3570⟩,⟨⟨(R u65 Z421 65),(R Z5171 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z7072 u16 16),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u53 Z2726 53),Z3801⟩,⟨⟨(R u15 Z719 15),(R Z5378 u120 120),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1822 4),(R Z7387 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2929 57),(R Z4238 u120 120)⟩,⟨⟨Z1088,(R Z5545 u114 114),Z1088,Z1088⟩,⟨Z2046,(R Z7681 u64 64),Z2046,Z2046⟩,Z3206,Z4730⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4894 u78 78) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z6737,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,(R u112 (R u111 Z2488 111) 112),Z3633⟩,⟨⟨(R Z487 u78 78),(R (R (R Z5218 u27 27) u91 91) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1594,Z7150,Z1594,Z1594⟩,Z2753,Z3859⟩,⟨⟨Z911,(R (R Z5430 u27 27) u91 91),Z911,Z911⟩,⟨(R u68 Z1864 68),(R Z7434 u16 16),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u60 (R u57 Z2949 57) 60),(R (R (R Z4338 u27 27) u91 91) u109 109)⟩,⟨⟨Z1128,Z5671,Z1128,Z1128⟩,⟨Z2151,(R Z7732 u64 64),Z2151,Z2151⟩,(R u112 Z3293 112),(R (R Z4780 u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4787 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1163,Z5701,Z1163,Z1163⟩,⟨Z2166,(R Z7786 u64 64),Z2166,Z2166⟩,Z3337⟩,⟨⟨Z248,Z5057,Z248,Z248⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6781 u16 16),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u112 Z2493 112),Z3671⟩,⟨⟨(R Z517 u27 27),Z5233,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u32 Z1607 32),(R Z7173 u16 16),(R u32 Z1607 32),(R u32 Z1607 32)⟩,(R u53 Z2758 53),Z3868⟩,⟨⟨Z917,(R (R (R Z5448 u27 27) u91 91) u114 114),Z917,Z917⟩,⟨(R u53 Z1885 53),(R (R Z7443 u16 16) u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2954 57),(R (R (R Z4354 u27 27) u91 91) u120 120)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4812 u27 27) u78 78) u91 91),Z35,Z35⟩,⟨(R u32 Z1202 32),(R Z5767 u109 109),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R Z2215 u47 47),Z3427⟩,⟨⟨Z330,(R (R Z5088 u27 27) u91 91),Z330,Z330⟩,⟨Z1497,(R Z6883 u64 64),Z1497,Z1497⟩,Z2634,Z3719⟩,⟨⟨(R u68 Z583 68),(R Z5302 u114 114),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1718,(R Z7295 u16 16),Z1718,Z1718⟩,(R u53 Z2819 53),(R Z3977 u78 78)⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5473 u27 27) u91 91) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1963,Z7502,Z1963,Z1963⟩,(R (R Z3050 u91 91) u124 124),(R Z4538 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4849 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1290,(R Z5837 u109 109),Z1290,Z1290⟩,(R u112 Z2269 112),Z3527⟩,⟨⟨(R u68 Z373 68),(R Z5134 u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1513 32),Z6972,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u60 Z2680 60),Z3775⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5334 u114 114),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1787,Z7344,Z1787,Z1787⟩,(R Z2881 u64 64),(R Z4174 u120 120)⟩,⟨⟨(R u53 Z1041 53),(R (R Z5502 u27 27) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2007,Z7645,Z2007,Z2007⟩,(R Z3180 u64 64),(R Z4647 u109 109)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4874 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1333,(R Z6670 u64 64),Z1333,Z1333⟩,(R u112 (R u111 Z2433 111) 112),Z3595⟩,⟨⟨(R u65 Z430 65),Z5198,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,(R Z7091 u46 46),Z1553,Z1553⟩,(R u53 Z2732 53),Z3828⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z5407 u114 114),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u4 Z1836 4),(R Z7397 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2937 121),Z4266⟩,⟨⟨Z1110,(R (R Z5562 u109 109) u120 120),Z1110,Z1110⟩,⟨(R u112 Z2067 112),Z7689,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3232 u47 47) u64 64),(R Z4756 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4795 u78 78) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1175,(R Z5709 u109 109),Z1175,Z1175⟩,⟨Z2178,(R Z7813 u46 46),Z2178,Z2178⟩,Z3352⟩,⟨⟨Z264,Z5064,Z264,Z264⟩,⟨Z1471,Z6796,Z1471,Z1471⟩,(R u112 Z2499 112),Z3680⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5266,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z7191 u16 16),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u53 Z2762 53),Z3876⟩,⟨⟨(R Z942 u27 27),(R (R Z5454 u27 27) u91 91),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1903 117),(R (R Z7457 u16 16) u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2979 121),(R (R Z4366 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4818 u78 78) u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5785 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,(R u111 Z2228 111),Z3455⟩,⟨⟨(R u4 Z335 4),(R (R Z5093 u27 27) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1501 32),(R Z6917 u16 16),(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2648,Z3727⟩,⟨⟨(R u68 Z590 68),Z5312,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1729,(R Z7300 u16 16),Z1729,Z1729⟩,(R u117 Z2843 117),(R (R (R Z3990 u27 27) u78 78) u91 91)⟩,⟨⟨(R u68 Z1004 68),(R (R Z5480 u27 27) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1969,(R Z7566 u64 64),Z1969,Z1969⟩,(R (R u60 Z3074 60) u64 64),(R Z4567 u114 114)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4857 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1302,(R Z6098 u64 64),Z1302,Z1302⟩,(R Z2292 u124 124),Z3534⟩,⟨⟨Z387,(R Z5149 u109 109),Z387,Z387⟩,⟨Z1517,(R Z7021 u64 64),Z1517,Z1517⟩,(R (R Z2715 u114 114) u120 120),Z3782⟩,⟨⟨Z669,Z5354,Z669,Z669⟩,⟨Z1808,(R Z7358 u46 46),Z1808,Z1808⟩,(R u57 Z2917 57),Z4206⟩,⟨⟨(R u117 Z1064 117),(R Z5526 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u111 Z2018 111),Z7650,(R u111 Z2018 111),(R u111 Z2018 111)⟩,Z3197,(R Z4690 u114 114)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1337,(R Z6694 u46 46),Z1337,Z1337⟩,(R u112 (R u111 Z2481 111) 112),Z3615⟩,⟨⟨Z446,(R (R Z5208 u27 27) u91 91),Z446,Z446⟩,⟨(R u32 (R u15 Z1561 15) 32),Z7118,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,(R u117 Z2740 117),Z3833⟩,⟨⟨(R u65 Z840 65),(R (R Z5421 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1851 68),(R Z7423 u16 16),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2942 121),Z4309⟩,⟨⟨Z1119,(R Z5583 u120 120),Z1119,Z1119⟩,⟨(R u57 Z2095 57),(R Z7708 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3237 u47 47),(R (R Z4760 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4801 u27 27) u78 78) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1181,(R Z5730 u109 109),Z1181,Z1181⟩,⟨Z2184,(R (R Z7829 u46 46) u64 64),Z2184,Z2184⟩,Z3359⟩,⟨⟨(R Z279 u78 78),Z5072,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1475,Z6827,Z1475,Z1475⟩,(R u121 (R u117 Z2544 117) 121),Z3686⟩,⟨⟨(R u4 Z555 4),(R Z5281 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z7201 u16 16) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,(R u117 Z2789 117),Z3880⟩,⟨⟨(R Z968 u91 91),(R (R (R Z5460 u27 27) u91 91) u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1928,(R (R Z7473 u16 16) u64 64),Z1928,Z1928⟩,(R u60 (R u57 Z3001 57) 60),(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4838 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u57 Z1254 57),(R Z5795 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u111 Z2234 111),Z3467⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5098 u27 27) u91 91) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1505,(R Z6935 u16 16),Z1505,Z1505⟩,Z2660,Z3733⟩,⟨⟨(R u15 Z603 15),(R (R Z5318 u27 27) u91 91),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R Z1761 u114 114),(R Z7305 u16 16),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u117 Z2847 117),(R (R Z4026 u78 78) u114 114)⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z5486 u27 27) u91 91) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1974,(R (R Z7629 u46 46) u64 64),Z1974,Z1974⟩,(R u57 (R u53 Z3116 53) 57),(R Z4589 u109 109)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4862 u78 78) u114 114),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1313,(R (R Z6336 u16 16) u46 46),Z1313,Z1313⟩,(R Z2320 u46 46),Z3564⟩,⟨⟨(R u1 Z404 1),Z5164,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1533,(R Z7036 u64 64),Z1533,Z1533⟩,(R u53 Z2721 53),Z3787⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z5362,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1816,(R Z7373 u46 46),Z1816,Z1816⟩,(R u57 Z2922 57),(R Z4222 u109 109)⟩,⟨⟨Z1076,Z5540,Z1076,Z1076⟩,⟨Z2033,(R Z7663 u46 46),Z2033,Z2033⟩,Z3203,(R Z4714 u120 120)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z4890 u78 78) u114 114) u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1394,(R Z6710 u64 64),Z1394,Z1394⟩,(R u112 (R u111 Z2485 111) 112),Z3619⟩,⟨⟨Z461,(R (R (R Z5214 u27 27) u91 91) u109 109),Z461,Z461⟩,⟨Z1568,(R Z7127 u64 64),Z1568,Z1568⟩,(R u117 Z2748 117),Z3841⟩,⟨⟨Z882,(R (R Z5426 u27 27) u91 91),Z882,Z882⟩,⟨(R u68 Z1859 68),(R Z7429 u16 16),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2946,(R (R Z4326 u27 27) u91 91)⟩,⟨⟨Z1125,(R Z5664 u109 109),Z1125,Z1125⟩,⟨Z2136,(R Z7726 u64 64),Z2136,Z2136⟩,(R u111 Z3256 111),(R Z4767 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1189,Z5759,Z1189,Z1189⟩,⟨Z2188,(R Z7844 u46 46),Z2188,Z2188⟩,Z3413⟩,⟨⟨(R u15 Z290 15),Z5078,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1485,(R Z6847 u64 64),Z1485,Z1485⟩,Z2582,Z3707⟩,⟨⟨(R u68 Z574 68),(R Z5290 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1694 65),(R Z7277 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2809 53),Z3884⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5467 u27 27) u91 91) u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1949 u46 46),(R (R Z7482 u16 16) u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z3013 57),(R Z4490 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4843 u78 78) u114 114),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5824 u109 109) u114 114) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u60 Z2245 60),Z3495⟩,⟨⟨(R u68 Z366 68),(R Z5107 u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1509,(R (R Z6945 u16 16) u64 64),Z1509,Z1509⟩,Z2667,Z3739⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z5325 u27 27) u91 91),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1765,Z7334,Z1765,Z1765⟩,Z2869,Z4126⟩,⟨⟨Z1023,(R (R (R Z5497 u27 27) u91 91) u114 114),Z1023,Z1023⟩,⟨Z1984,Z7637,Z1984,Z1984⟩,(R u121 (R u117 Z3142 117) 121),Z4619⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4867 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1326,Z6494,Z1326,Z1326⟩,(R u112 Z2388 112),Z3589⟩,⟨⟨(R u65 Z422 65),(R Z5182 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z7073 u16 16),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u53 Z2727 53),Z3806⟩,⟨⟨(R u15 Z722 15),Z5381,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1825 4),(R Z7388 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 Z2930 121),Z4246⟩,⟨⟨Z1098,(R Z5547 u120 120),Z1098,Z1098⟩,⟨(R Z2052 u48 48),(R Z7683 u46 46),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3207,Z4731⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4897 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z6744 u46 46),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,(R u112 (R u111 Z2489 111) 112),Z3637⟩,⟨⟨(R Z488 u78 78),(R (R Z5220 u27 27) u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z7166 u64 64),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,(R u53 Z2754 53),Z3860⟩,⟨⟨(R Z913 u114 114),(R (R Z5443 u27 27) u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1865,(R Z7435 u16 16),Z1865,Z1865⟩,(R u60 (R u57 Z2950 57) 60),(R (R (R Z4339 u27 27) u91 91) u109 109)⟩,⟨⟨Z1129,Z5679,Z1129,Z1129⟩,⟨(R Z2157 u46 46),(R Z7747 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z4782 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4789 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1164,(R Z5704 u120 120),Z1164,Z1164⟩,⟨Z2167,(R Z7792 u46 46),Z2167,Z2167⟩,Z3339⟩,⟨⟨Z249,(R (R Z5058 u27 27) u91 91),Z249,Z249⟩,⟨Z1447,(R Z6783 u16 16),Z1447,Z1447⟩,(R u112 Z2495 112),Z3674⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z5234,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u32 Z1608 32),(R Z7184 u46 46),(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u53 Z2759 53),Z3873⟩,⟨⟨Z924,(R (R (R Z5450 u27 27) u91 91) u120 120),Z924,Z924⟩,⟨(R u53 Z1887 53),(R Z7444 u16 16),(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u57 Z2955 57),(R (R (R Z4355 u27 27) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4814 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5774 u114 114),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,(R u111 Z2221 111),Z3451⟩,⟨⟨(R Z332 u79 79),(R (R Z5090 u27 27) u91 91),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1498,(R Z6900 u64 64),Z1498,Z1498⟩,Z2635,Z3722⟩,⟨⟨(R u68 Z586 68),(R Z5303 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1720,(R Z7296 u16 16),Z1720,Z1720⟩,(R u53 Z2820 53),(R Z3979 u78 78)⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5475 u27 27) u91 91) u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1965,Z7512,Z1965,Z1965⟩,(R u60 Z3060 60),Z4546⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4850 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1294,(R Z5856 u114 114),Z1294,Z1294⟩,(R u112 Z2273 112),Z3528⟩,⟨⟨(R u68 Z377 68),Z5136,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1514 32),(R Z6991 u64 64),(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R u60 Z2681 60),Z3776⟩,⟨⟨Z657,Z5338,Z657,Z657⟩,⟨Z1788,(R Z7349 u46 46),Z1788,Z1788⟩,(R Z2883 u64 64),Z4182⟩,⟨⟨(R u53 Z1043 53),(R (R (R Z5504 u27 27) u91 91) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2010,Z7646,Z2010,Z2010⟩,(R (R Z3181 u46 46) u64 64),(R Z4674 u114 114)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4875 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1334,(R Z6672 u64 64),Z1334,Z1334⟩,(R u112 (R u111 Z2435 111) 112),Z3596⟩,⟨⟨(R u65 Z431 65),(R Z5200 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1555 32),Z7108,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u53 Z2735 53),Z3829⟩,⟨⟨(R u1 Z814 1),(R Z5414 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),(R Z7401 u16 16),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 Z2938 121),(R Z4290 u114 114)⟩,⟨⟨Z1113,(R Z5564 u109 109),Z1113,Z1113⟩,⟨(R Z2079 u120 120),Z7692,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R Z3233 u64 64),(R Z4757 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4797 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1177,Z5715,Z1177,Z1177⟩,⟨Z2179,(R (R Z7814 u46 46) u64 64),Z2179,Z2179⟩,Z3353⟩,⟨⟨Z270,(R Z5065 u109 109),Z270,Z270⟩,⟨Z1472,Z6819,Z1472,Z1472⟩,(R u112 Z2506 112),Z3682⟩,⟨⟨Z546,(R Z5269 u109 109),Z546,Z546⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z7192 u16 16),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,(R u53 Z2763 53),Z3877⟩,⟨⟨Z956,(R (R Z5455 u27 27) u91 91),Z956,Z956⟩,⟨(R u117 Z1907 117),(R (R Z7460 u16 16) u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2982 121),(R (R Z4367 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4820 u78 78) u114 114),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5788,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,Z2230,Z3456⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5094 u27 27) u91 91) u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1502 32),(R Z6928 u46 46),(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2649,Z3729⟩,⟨⟨Z595,(R (R Z5313 u27 27) u91 91),Z595,Z595⟩,⟨Z1734,(R Z7301 u16 16),Z1734,Z1734⟩,(R u117 Z2844 117),(R (R (R Z3992 u27 27) u78 78) u91 91)⟩,⟨⟨(R u68 Z1006 68),(R (R (R (R Z5482 u27 27) u91 91) u109 109) u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1971,Z7568,Z1971,Z1971⟩,(R (R u60 Z3075 60) u64 64),(R Z4574 u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4858 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1305,(R Z6100 u64 64),Z1305,Z1305⟩,(R (R Z2316 u46 46) u47 47),Z3540⟩,⟨⟨(R u1 Z389 1),Z5155,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1518,(R Z7026 u64 64),Z1518,Z1518⟩,(R (R Z2716 u114 114) u124 124),Z3783⟩,⟨⟨(R Z673 u16 16),(R Z5355 u109 109),(R Z673 u16 16),(R Z673 u16 16)⟩,⟨Z1813,(R Z7361 u64 64),Z1813,Z1813⟩,(R u57 Z2918 57),Z4210⟩,⟨⟨(R u117 Z1065 117),(R Z5528 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u111 Z2021 111),(R Z7651 u64 64),(R u111 Z2021 111),(R u111 Z2021 111)⟩,Z3198,(R Z4692 u114 114)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4881 u78 78) u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1338,(R (R Z6698 u46 46) u64 64),Z1338,Z1338⟩,(R u112 (R u111 Z2482 111) 112),Z3616⟩,⟨⟨Z452,(R (R Z5211 u27 27) u91 91),Z452,Z452⟩,⟨(R u32 Z1562 32),Z7119,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u117 Z2741 117),Z3835⟩,⟨⟨(R u65 Z845 65),(R (R Z5422 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),(R Z7424 u16 16),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2943 121),Z4311⟩,⟨⟨Z1120,Z5586,Z1120,Z1120⟩,⟨(R u121 Z2112 121),(R Z7711 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u111 Z3243 111),(R Z4763 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1182,Z5746,Z1182,Z1182⟩,⟨Z2185,(R Z7832 u64 64),Z2185,Z2185⟩,Z3373⟩,⟨⟨(R Z280 u78 78),(R (R Z5073 u27 27) u91 91),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1476,Z6829,Z1476,Z1476⟩,Z2573,Z3690⟩,⟨⟨(R u4 Z560 4),Z5283,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u1 Z1663 1),Z7228,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2805 u114 114) u120 120),Z3881⟩,⟨⟨(R Z969 u91 91),(R (R Z5462 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1937,(R (R Z7475 u16 16) u46 46),Z1937,Z1937⟩,(R u60 (R u57 Z3002 57) 60),Z4470⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4839 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1256 u27 27),(R Z5813 u120 120),(R Z1256 u27 27),(R Z1256 u27 27)⟩,Z2235,Z3489⟩,⟨⟨(R u4 Z353 4),(R (R Z5100 u27 27) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1506,(R Z6936 u16 16),Z1506,Z1506⟩,Z2661,Z3735⟩,⟨⟨Z609,(R (R (R Z5319 u27 27) u91 91) u109 109),Z609,Z609⟩,⟨(R Z1762 u114 114),(R (R Z7306 u16 16) u64 64),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u117 Z2848 117),(R (R Z4034 u78 78) u120 120)⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5487 u27 27) u91 91) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1975,(R Z7632 u64 64),Z1975,Z1975⟩,(R u57 (R u53 Z3122 53) 57),(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4863 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1314,(R (R Z6346 u16 16) u64 64),Z1314,Z1314⟩,(R Z2321 u47 47),Z3566⟩,⟨⟨(R u65 Z415 65),(R (R Z5168 u109 109) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1535,(R Z7053 u16 16),Z1535,Z1535⟩,(R u53 Z2724 53),Z3789⟩,⟨⟨(R u15 Z716 15),Z5363,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1817,(R Z7382 u64 64),Z1817,Z1817⟩,(R u57 Z2927 57),(R Z4230 u114 114)⟩,⟨⟨Z1077,Z5542,Z1077,Z1077⟩,⟨Z2040,(R Z7666 u64 64),Z2040,Z2040⟩,Z3204,(R Z4718 u120 120)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4892 u78 78) u114 114),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z6712 u64 64),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,(R u112 (R u111 Z2486 111) 112),Z3620⟩,⟨⟨Z462,(R (R (R Z5216 u27 27) u91 91) u114 114),Z462,Z462⟩,⟨(R u15 Z1569 15),Z7135,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u117 Z2751 117),Z3854⟩,⟨⟨Z885,(R (R (R Z5427 u27 27) u91 91) u120 120),Z885,Z885⟩,⟨(R u68 Z1860 68),(R (R Z7430 u16 16) u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u60 (R u57 Z2947 57) 60),(R (R Z4330 u27 27) u91 91)⟩,⟨⟨Z1126,(R Z5666 u114 114),Z1126,Z1126⟩,⟨Z2138,(R Z7728 u46 46),Z2138,Z2138⟩,(R u111 Z3257 111),(R (R (R Z4769 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4807 u27 27) u78 78) u91 91) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1191 32),Z5760,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2189,(R (R Z7845 u46 46) u64 64),Z2189,Z2189⟩,Z3417⟩,⟨⟨(R u15 Z301 15),(R Z5080 u109 109),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1487,(R Z6877 u64 64),Z1487,Z1487⟩,Z2585,Z3710⟩,⟨⟨(R u68 Z577 68),(R Z5291 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1698 65),(R Z7282 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2810 53),Z3885⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5469 u27 27) u91 91) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1954,(R (R Z7484 u16 16) u46 46),Z1954,Z1954⟩,(R u121 Z3036 121),(R Z4498 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4845 u78 78) u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1279 121),(R (R Z5827 u109 109) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u60 Z2256 60),Z3498⟩,⟨⟨(R u68 Z367 68),(R Z5111 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1510,Z6953,Z1510,Z1510⟩,(R u60 Z2668 60),Z3741⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z5326 u27 27) u91 91),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1771,(R Z7339 u46 46),Z1771,Z1771⟩,Z2875,(R (R Z4130 u27 27) u91 91)⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z5498 u27 27) u91 91) u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1998 u47 47),(R Z7639 u46 46),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z4626 u109 109) u114 114)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4868 u78 78) u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1327,(R Z6518 u46 46),Z1327,Z1327⟩,Z2391,Z3591⟩,⟨⟨(R u65 Z424 65),(R Z5188 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z7078 u16 16) u46 46),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u53 Z2728 53),Z3823⟩,⟨⟨(R (R (R u15 Z728 15) u16 16) u47 47),(R (R Z5391 u109 109) u114 114),(R (R (R u15 Z728 15) u16 16) u47 47),(R (R (R u15 Z728 15) u16 16) u47 47)⟩,⟨(R u4 Z1827 4),(R Z7391 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2932 121),Z4250⟩,⟨⟨Z1100,Z5550,Z1100,Z1100⟩,⟨(R Z2055 u48 48),(R (R Z7684 u46 46) u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3208,(R Z4752 u78 78)⟩⟩,⟨⟨⟨Z228,(R (R Z4899 u78 78) u120 120),Z228,Z228⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z6747 u64 64),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,(R u112 (R u111 Z2490 111) 112),Z3641⟩,⟨⟨(R Z491 u78 78),(R (R Z5221 u27 27) u91 91),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z7168 u46 46),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u53 Z2755 53),Z3861⟩,⟨⟨(R Z914 u114 114),(R (R Z5444 u27 27) u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1871,(R Z7439 u16 16),Z1871,Z1871⟩,(R u57 Z2951 57),(R (R (R Z4346 u27 27) u91 91) u114 114)⟩,⟨⟨Z1134,(R (R Z5683 u109 109) u120 120),Z1134,Z1134⟩,⟨(R Z2159 u46 46),(R Z7762 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3317,(R Z4783 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19647 ok19647)
