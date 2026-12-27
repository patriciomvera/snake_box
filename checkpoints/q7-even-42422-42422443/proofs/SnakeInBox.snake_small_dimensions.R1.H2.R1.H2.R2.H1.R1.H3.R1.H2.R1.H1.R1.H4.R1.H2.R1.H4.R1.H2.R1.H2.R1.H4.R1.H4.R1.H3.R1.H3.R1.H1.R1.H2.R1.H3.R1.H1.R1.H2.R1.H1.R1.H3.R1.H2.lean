import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s21173 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6862999537914772619308) (lf 155653) (lf 155653)) (node (lf 11745468587) (lf 124809335472216) (lf 11745468587) (lf 11745468587)) (node (lf 134705007239381) (lf 8560136014899087638560) (lf 134705007239381) (lf 134705007239381)) (lf 3178789)) (node (node (lf 42333143932939) (lf 981880384734838830) (lf 42333143932939) (lf 42333143932939)) (node (lf 1466419) (lf 936857583540027404) (lf 1466419) (lf 1466419)) (node (lf 1827025) (lf 122060556140600) (lf 1827025) (lf 1827025)) (lf 3539313)) (node (node (lf 118208171548823) (lf 119859250413626) (lf 118208171548823) (lf 118208171548823)) (node (lf 68723570810925) (lf 122060555796494) (lf 68723570810925) (lf 68723570810925)) (lf 1958059) (lf 116557158711350)) (node (node (lf 10805829785) (lf 124808529543180) (lf 10805829785) (lf 10805829785)) (node (lf 14564270279) (lf 999889287296352278) (lf 14564270279) (lf 14564270279)) (lf 8389566549) (lf 112155421147164))) (node (node (node (lf 7158066364012550996100) (lf 918828890305691692) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238057828838834188) (lf 6051198665889813790732) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12618104419007622332438) (lf 1044949473497514016) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3424567)) (node (node (lf 96217938911371) (lf 112162266251316) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 6936651389728249266190) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1859779) (lf 972891881875374148) (lf 1859779) (lf 1859779)) (lf 3383707)) (node (node (lf 5972959257) (lf 13691240524) (lf 5972959257) (lf 5972959257)) (node (lf 69823216607263) (lf 720657308400746516) (lf 69823216607263) (lf 69823216607263)) (lf 8389500973) (lf 14227767301)) (node (node (lf 99517413499043) (lf 124809334915092) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679437) (lf 999902481436082198) (lf 1679437) (lf 1679437)) (lf 1024123) (lf 1015836))) (node (node (node (lf 1630343) (lf 11543740460) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 720652910354235404) (lf 1433647) (lf 1433647)) (node (lf 1549287205854838808) (lf 120960239042596) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3260741)) (node (node (lf 14026940559) (lf 954865381221548086) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930791) (lf 8560009904213916385294) (lf 34638441930791) (lf 34638441930791)) (lf 135805189808295) (lf 229383)) (node (node (lf 14698373267) (lf 117661971955796) (lf 14698373267) (lf 14698373267)) (node (lf 1613893) (lf 999895884231999508) (lf 1613893) (lf 1613893)) (lf 16040902830) (lf 1032199)) (node (node (lf 783718705347707014) (lf 124809335046180) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8117504253868195217548) (lf 6789140497428692369440) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3162371) (lf 810734797969588254))) (node (node (node (lf 1384601) (lf 11677384750) (lf 1384601) (lf 1384601)) (node (lf 1071953480082866318) (lf 936845488911941644) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 9224371956933029675210) (lf 846773491130138672) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3318163)) (node (node (lf 1220629) (lf 1035945568885194806) (lf 1220629) (lf 1220629)) (node (lf 11585104751533025091634) (lf 828740400922951694) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 15638003880) (lf 94566925910060)) (node (node (lf 34636831121431) (lf 126458467762266) (lf 34636831121431) (lf 34636831121431)) (node (lf 127007083520195) (lf 122059750539284) (lf 127007083520195) (lf 127007083520195)) (lf 2007267) (lf 837768490630152220)) (node (node (lf 11342766245) (lf 124809335210040) (lf 11342766245) (lf 11342766245)) (node (lf 5839151171) (lf 7969786161343779700768) (lf 5839151171) (lf 5839151171)) (lf 3260685) (lf 86869874950174)))) (node (node (node (node (lf 286739) (lf 810742499248603180) (lf 286739) (lf 286739)) (node (lf 11745452195) (lf 5460875833932270125068) (lf 11745452195) (lf 11745452195)) (node (lf 134705007206597) (lf 120957016981536) (lf 134705007206597) (lf 134705007206597)) (lf 3162407)) (node (node (lf 81000834017446539126980612) (lf 11677974574) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550840499) (lf 990910674673270796) (lf 12550840499) (lf 12550840499)) (node (lf 1810649) (lf 122059750867004) (lf 1810649) (lf 1810649)) (lf 3252619)) (node (node (lf 963853893275631750) (lf 12483280954) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685107373) (lf 6789077440436839301140) (lf 12685107373) (lf 12685107373)) (lf 2056363) (lf 442375)) (node (node (lf 2617548835) (lf 1022407284896333838) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 990883187553255446) (lf 15638012101) (lf 15638012101)) (lf 7852433461) (lf 112158642372636))) (node (node (node (lf 565253) (lf 94566322126892) (lf 565253) (lf 565253)) (node (lf 97318390243469) (lf 666609714825691148) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110881943) (lf 122060555943968) (lf 122610110881943) (lf 122610110881943)) (lf 3277113)) (node (node (lf 783713206245908614) (lf 117659824472116) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 99517816152213) (lf 999881590177972238) (lf 99517816152213) (lf 99517816152213)) (node (lf 1892455) (lf 122060556255302) (lf 1892455) (lf 1892455)) (lf 3506559)) (node (node (lf 12416393367) (lf 981902372551442510) (lf 12416393367) (lf 12416393367)) (node (lf 1548449) (lf 999887088138846228) (lf 1548449) (lf 1548449)) (lf 1957999) (lf 14362386518)) (node (node (lf 810740302977712260) (lf 1022435872735952918) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 114912724082885) (lf 936856484699471894) (lf 114912724082885) (lf 114912724082885)) (lf 2056411) (lf 6862963501421172195358))) (node (node (node (lf 79791760605869320014184452) (lf 6862999539014284247086) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 8560009903114404757516) (lf 34637904994319) (lf 34637904994319)) (node (lf 14564384969) (lf 8560081975002093977638) (lf 14564384969) (lf 14564384969)) (lf 3457359)) (node (node (lf 14027202705) (lf 102262903357494) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855638) (lf 8560027918612425900046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 9076843046387410583718) (lf 86870478929950)) (node (node (lf 119859250970770) (lf 14227898452) (lf 119859250970770) (lf 119859250970770)) (node (lf 97926681115941660810297348) (lf 990893083023835156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 974965) (lf 10603446300)) (node (node (lf 1035923583015338118) (lf 1022425978204897318) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898083468) (lf 7969732118148251156512) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3482023) (lf 837756396002263070))) (node (node (node (lf 1138699) (lf 837765196524503086) (lf 1138699) (lf 1138699)) (node (lf 3288719405) (lf 990893082486964236) (lf 3288719405) (lf 3288719405)) (node (lf 14832804045) (lf 122057602351152) (lf 14832804045) (lf 14832804045)) (lf 3359079)) (node (node (lf 117110136283283) (lf 15435874358) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685107379) (lf 999902480899211278) (lf 12685107379) (lf 12685107379)) (lf 909387) (lf 95666437537838)) (node (node (lf 1288063580436160526) (lf 15435874404) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 1035937878814244998) (lf 6125039690877872898070) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2023651) (lf 102258474139676)) (node (node (lf 11879653541) (lf 124809335242812) (lf 11879653541) (lf 11879653541)) (node (lf 14295916739) (lf 6936804522011184791584) (lf 14295916739) (lf 14295916739)) (lf 3277077) (lf 981871588641816606)))) (node (node (node (node (lf 1204359) (lf 963864884029079596) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 6789041407241773760524) (lf 12550758539) (lf 12550758539)) (node (lf 8117540287063797563540) (lf 936856485370560544) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3522861)) (node (node (lf 774698310208405636) (lf 12080037940) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824083) (lf 6493920524759159963662) (lf 12550824083) (lf 12550824083)) (node (lf 1777873) (lf 122058944577598) (lf 1777873) (lf 1777873)) (lf 3375485)) (node (node (lf 1677910037) (lf 112158642389068) (lf 1677910037) (lf 1677910037)) (node (lf 34638576148511) (lf 990874391325884436) (lf 34638576148511) (lf 34638576148511)) (lf 893029) (lf 981896877879017548)) (node (node (lf 12013854883) (lf 124808529559566) (lf 12013854883) (lf 12013854883)) (node (lf 6107537483) (lf 999895884366217238) (lf 6107537483) (lf 6107537483)) (lf 8523800679) (lf 14227767324))) (node (node (node (lf 1613957) (lf 117659287601196) (lf 1613957) (lf 1613957)) (node (lf 130304812884133) (lf 8559955859918876213260) (lf 130304812884133) (lf 130304812884133)) (node (lf 135804116066455) (lf 990888686051000356) (lf 135804116066455) (lf 135804116066455)) (lf 3473723)) (node (node (lf 2214731791) (lf 12080414772) (lf 2214731791) (lf 2214731791)) (node (lf 134702591025317) (lf 6789122473134578204686) (lf 134702591025317) (lf 134702591025317)) (node (lf 108203214782563297027211302) (lf 127558114476136) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 98965106622492)) (node (node (lf 14563877013) (lf 14630469710) (lf 14563877013) (lf 14563877013)) (node (lf 103366442483872) (lf 990882087907393556) (lf 103366442483872) (lf 103366442483872)) (lf 909359) (lf 819207)) (node (node (lf 56628540203047) (lf 1044959918186889238) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301381) (lf 120960238927894) (lf 121510062301381) (lf 121510062301381)) (lf 1711436586065756220) (lf 774706005648179230))) (node (node (node (lf 1646727) (lf 98967723868206) (lf 1646727) (lf 1646727)) (node (lf 91277957943849737030778894) (lf 999889286625263628) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 977398781112287384) (lf 990895283255083046) (lf 977398781112287384) (lf 977398781112287384)) (lf 3227993)) (node (node (lf 10134659219) (lf 13690830902) (lf 10134659219) (lf 10134659219)) (node (lf 11511025036863824265240) (lf 7305658328797149446158) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 57731273498665) (lf 1035914782559158279)) (node (node (lf 33537319477269) (lf 119861129461846) (lf 33537319477269) (lf 33537319477269)) (node (lf 918844288368394372) (lf 7969840197942238478356) (lf 918844288368394372) (lf 918844288368394372)) (lf 974931) (lf 1035922479140667420)) (node (node (lf 3825541159) (lf 1044959919260631078) (lf 3825541159) (lf 3825541159)) (node (lf 12322920480632667160590) (lf 6789149504627947126816) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 3211529) (lf 7527109338470707314718))) (node (node (node (lf 11476770955) (lf 981880382318821422) (lf 11476770955) (lf 11476770955)) (node (lf 97318524526761) (lf 936852085981806604) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967038111) (lf 120960239140912) (lf 14967038111) (lf 14967038111)) (lf 3391851)) (node (node (lf 954862087049461892) (lf 112162668904506) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548349) (lf 7305793436785970806798) (lf 1548349) (lf 1548349)) (lf 109412288176133264657432618) (lf 11678031918)) (node (node (lf 14966595743) (lf 15436054630) (lf 14966595743) (lf 14966595743)) (node (lf 4899528773) (lf 720658407912374294) (lf 4899528773) (lf 4899528773)) (lf 2056403) (lf 119852807667740)) (node (node (lf 15637815465) (lf 1022435875957178438) (lf 15637815465) (lf 15637815465)) (node (lf 14430134419) (lf 990893083829141536) (lf 14430134419) (lf 14430134419)) (lf 3490077) (lf 10604216350)))) (node (node (node (node (lf 1597579) (lf 102266124582956) (lf 1597579) (lf 1597579)) (node (lf 33538393350157) (lf 990869992742436876) (lf 33538393350157) (lf 33538393350157)) (node (lf 9003002018649834291348) (lf 8560181050895361425440) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244337)) (node (node (lf 1171471) (lf 102266661453876) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 7969660050658608447502) (lf 33538930286613) (lf 33538930286613)) (node (lf 1859683) (lf 127557308317758) (lf 1859683) (lf 1859683)) (lf 3473789)) (node (node (lf 2214797333) (lf 981896877275037772) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705567) (lf 6125039689778361270292) (lf 69823216705567) (lf 69823216705567)) (lf 8389501029) (lf 112159112527948)) (node (node (lf 88253503491431971867082756) (lf 1044959917650018318) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758980235) (lf 999900282412793878) (lf 13758980235) (lf 13758980235)) (lf 7986798647) (lf 14630469660))) (node (node (node (lf 581639) (lf 981879285088993324) (lf 581639) (lf 581639)) (node (lf 8707655931444491223180) (lf 999881590043754508) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9076770979996205891734) (lf 936852087592419364) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277119)) (node (node (lf 3288604689) (lf 12080627764) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424759956) (lf 936836692953006094) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 135805324288167) (lf 9060515868)) (node (node (lf 14698143891) (lf 126452293746766) (lf 14698143891) (lf 14698143891)) (node (lf 14161584323) (lf 6936768486617095995412) (lf 14161584323) (lf 14161584323)) (lf 8523735119) (lf 1089660)) (node (node (lf 96218610196643) (lf 1022413883442593828) (lf 96218610196643) (lf 96218610196643)) (node (lf 130306960629957) (lf 122060555862038) (lf 130306960629957) (lf 130306960629957)) (lf 14093884496544902529086) (lf 7527055295275178770462))) (node (node (node (lf 1646725) (lf 918829986595913774) (lf 1646725) (lf 1646725)) (node (lf 131403519221903) (lf 990883186882166796) (lf 131403519221903) (lf 131403519221903)) (node (lf 1558312547387064394) (lf 122060555993126) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3391835)) (node (node (lf 1237139) (lf 639030) (lf 1237139) (lf 1237139)) (node (lf 12416622745) (lf 7305703364793423233038) (lf 12416622745) (lf 12416622745)) (lf 15638249640) (lf 86869874556935)) (node (node (lf 1279055281669775372) (lf 14362312790) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 1630279) (lf 114359141908500) (lf 1630279) (lf 1630279)) (lf 679987) (lf 95661135872028)) (node (node (lf 7046766629) (lf 124809335144496) (lf 7046766629) (lf 7046766629)) (node (lf 1728595) (lf 6936768493214165762080) (lf 1728595) (lf 1728595)) (lf 3326217) (lf 918821190637289502))) (node (node (node (lf 13624270987) (lf 954858786836348974) (lf 13624270987) (lf 13624270987)) (node (lf 11879702673) (lf 8560136003903971360780) (lf 11879702673) (lf 11879702673)) (node (lf 1827037) (lf 114361557827640) (lf 1827037) (lf 1827037)) (lf 3408241)) (node (node (lf 84022336846697872777953286) (lf 954865382295502906) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33539064438813) (lf 8560181040999756775438) (lf 33539064438813) (lf 33539064438813)) (lf 1941707) (lf 12080701492)) (node (node (lf 999887088878010510) (lf 1022395190134030348) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 7047028805) (lf 990879889018322966) (lf 7047028805) (lf 7047028805)) (lf 1728691) (lf 8456159260)) (node (node (lf 3959791659) (lf 124809066971224) (lf 3959791659) (lf 3959791659)) (node (lf 48933972254741) (lf 936852087323983904) (lf 48933972254741) (lf 48933972254741)) (lf 3178785) (lf 6862972516317008347180))))) (node (node (node (node (node (lf 155659) (lf 810742496161595436) (lf 155659) (lf 155659)) (node (lf 11611234467) (lf 1044959922616074328) (lf 11611234467) (lf 11611234467)) (node (lf 121510599237781) (lf 882793492458749984) (lf 121510599237781) (lf 121510599237781)) (lf 3195173)) (node (node (lf 42333143965709) (lf 11677761582) (lf 42333143965709) (lf 42333143965709)) (node (lf 3691421747) (lf 972891878117277708) (lf 3691421747) (lf 3691421747)) (node (lf 14966988961) (lf 120958896029756) (lf 14966988961) (lf 14966988961)) (lf 3359091)) (node (node (lf 118208171532435) (lf 12483067962) (lf 118208171532435) (lf 118208171532435)) (node (lf 68723570810909) (lf 1044957168870948878) (lf 68723570810909) (lf 68723570810909)) (lf 1859787) (lf 119855693643830)) (node (node (lf 1319071) (lf 1022435872064864268) (lf 1319071) (lf 1319071)) (node (lf 15638012103) (lf 6494001593950499291158) (lf 15638012103) (lf 15638012103)) (lf 8389566517) (lf 981896874993221660))) (node (node (node (lf 106501) (lf 963864884029276204) (lf 106501) (lf 106501)) (node (lf 103915460059301) (lf 6124985642184786214924) (lf 103915460059301) (lf 103915460059301)) (node (lf 119311441748119) (lf 990910676015448096) (lf 119311441748119) (lf 119311441748119)) (lf 3178809)) (node (node (lf 6420178585566483398790) (lf 12080234548) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973740197) (lf 7305586271203111387150) (lf 101716973740197) (lf 101716973740197)) (node (lf 1859747) (lf 120960239304772) (lf 1859747) (lf 1859747)) (lf 3408255)) (node (node (lf 5973155865) (lf 112158642765900) (lf 5973155865) (lf 5973155865)) (node (lf 11732412989545260630046) (lf 936836693355659284) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 7315497005) (lf 14228168788)) (node (node (lf 99517413531813) (lf 1022408384944848918) (lf 99517413531813) (lf 99517413531813)) (node (lf 1495254455082893380) (lf 114359276126230) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 1040507) (lf 1032220))) (node (node (node (lf 598023) (lf 11543756844) (lf 598023) (lf 598023)) (node (lf 26941189349391) (lf 936836692818788364) (lf 26941189349391) (lf 26941189349391)) (node (lf 1549287205720621080) (lf 6789194543922755797030) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3342661)) (node (node (lf 10805715085) (lf 963872580610506806) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930775) (lf 6125057700878335901710) (lf 34638441930775) (lf 34638441930775)) (lf 9076870068535266394310) (lf 1105948)) (node (node (lf 14698373259) (lf 963886876946251860) (lf 14698373259) (lf 14698373259)) (node (lf 55531042086981) (lf 6936804515414115024916) (lf 55531042086981) (lf 55531042086981)) (lf 202317522370664) (lf 1106046)) (node (node (lf 8486285992611741450374) (lf 1044959919126413348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707800064226900869260) (lf 6936714450018637217824) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3195139) (lf 6862999530218191224862))) (node (node (node (lf 1646745) (lf 95665833558062) (lf 1646745) (lf 1646745)) (node (lf 1071953480082833550) (lf 990888684440387596) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832853205) (lf 990895283926171696) (lf 14832853205) (lf 14832853205)) (lf 3514795)) (node (node (lf 46732801187861) (lf 14362001462) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751533025091626) (lf 999900281875922958) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 909421) (lf 954857687928700972)) (node (node (lf 34636831121423) (lf 14630748250) (lf 34636831121423) (lf 34636831121423)) (node (lf 127008023060679) (lf 990910675210141716) (lf 127008023060679) (lf 127008023060679)) (lf 2007251) (lf 12080021532)) (node (node (lf 11879653543) (lf 1044959920468590648) (lf 11879653543) (lf 11879653543)) (node (lf 5839151123) (lf 990888685782564896) (lf 5839151123) (lf 5839151123)) (lf 3162383) (lf 116558836432926)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810742499382820908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 5903597691702104670220) (lf 12550791339) (lf 12550791339)) (node (lf 121510330671253) (lf 122056528609312) (lf 121510330671253) (lf 121510330671253)) (lf 3260711)) (node (node (lf 81000834017453136398098436) (lf 95665968349230) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12148170915) (lf 122060555780108) (lf 12148170915) (lf 12148170915)) (node (lf 1810641) (lf 122060556173372) (lf 1810641) (lf 1810641)) (lf 3449251)) (node (node (lf 963857191877664902) (lf 102263038115898) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12685058221) (lf 6936651393026784149524) (lf 12685058221) (lf 12685058221)) (lf 1663147) (lf 954865384510095418)) (node (node (lf 11208532131) (lf 1022408384407977998) (lf 11208532131) (lf 11208532131)) (node (lf 15638077641) (lf 936845489583030294) (lf 15638077641) (lf 15638077641)) (lf 16443416757) (lf 116553870327836))) (node (node (node (lf 1155205) (lf 94566456344620) (lf 1155205) (lf 1155205)) (node (lf 130304007577765) (lf 7231790286609372577804) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311441649815) (lf 1044956070567280672) (lf 119311441649815) (lf 119311441649815)) (lf 3309881)) (node (node (lf 783713206178758790) (lf 963869284625989684) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447589) (lf 6051252710184853962766) (lf 103916265447589) (lf 103916265447589)) (node (lf 57731273252903) (lf 120960776274008) (lf 57731273252903) (lf 57731273252903)) (lf 3539327)) (node (node (lf 14563877015) (lf 14362001486) (lf 14563877015) (lf 14563877015)) (node (lf 1515697) (lf 8560009907512451268628) (lf 1515697) (lf 1515697)) (lf 909415) (lf 14630821978)) (node (node (lf 810742502000967812) (lf 124809334931478) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724082829) (lf 990899680227917846) (lf 114912724082829) (lf 114912724082829)) (lf 2056379) (lf 7527046288075924013086))) (node (node (node (lf 1187975) (lf 7527082325669036064814) (lf 1187975) (lf 1187975)) (node (lf 34637770711055) (lf 6789140486433576091660) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564384921) (lf 936849888703348774) (lf 14564384921) (lf 14564384921)) (lf 3424597)) (node (node (lf 7674638256168252850316) (lf 102263037575222) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730989123407757334) (lf 6494001589552452780046) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 9076870067985174806694) (lf 954849991481524254)) (node (node (lf 119859250970762) (lf 126458065109076) (lf 119859250970762) (lf 119859250970762)) (node (lf 117111747289283) (lf 8560117993903508357140) (lf 117111747289283) (lf 117111747289283)) (lf 958563) (lf 86869874556956)) (node (node (lf 1384489) (lf 124808529756198) (lf 1384489) (lf 1384489)) (node (lf 1504262753983479878) (lf 990882088712699936) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 3514795) (lf 918821190502891550))) (node (node (node (lf 1006739467) (lf 837765196658720814) (lf 1006739467) (lf 1006739467)) (node (lf 3288719401) (lf 999900281741705228) (lf 3288719401) (lf 3288719401)) (node (lf 121510666338508) (lf 936856486444302384) (lf 121510666338508) (lf 121510666338508)) (lf 3424615)) (node (node (lf 117110136316053) (lf 1015862) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685107371) (lf 114358739255310) (lf 12685107371) (lf 12685107371)) (lf 909355) (lf 837765197128482862)) (node (node (lf 1288063580368977934) (lf 1015908) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8486466154191170060422) (lf 6493974572352735019030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2023635) (lf 112155286749212)) (node (node (lf 12416524453) (lf 15235416126) (lf 12416524453) (lf 12416524453)) (node (lf 14295916691) (lf 828750296527601696) (lf 14295916691) (lf 14295916691)) (lf 3162391) (lf 10604019742)))) (node (node (node (node (lf 1597575) (lf 11543167020) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 639588117061419020) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 7969876233336327274528) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3457327)) (node (node (lf 918813498284261508) (lf 98964368441396) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 837768498751226002) (lf 6789068429939049660430) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1777825) (lf 114362497417278) (lf 1777825) (lf 1777825)) (lf 3391869)) (node (node (lf 2214797335) (lf 8043744298613848326220) (lf 2214797335) (lf 2214797335)) (node (lf 69823216705591) (lf 999881590580625428) (lf 69823216705591) (lf 69823216705591)) (lf 1024109) (lf 112159112331340)) (node (node (lf 8338730055520019054755) (lf 1022435872199081998) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107553867) (lf 828744798969462806) (lf 6107553867) (lf 6107553867)) (lf 8523800663) (lf 116556688949276))) (node (node (node (lf 122887) (lf 963864886579478572) (lf 122887) (lf 122887)) (node (lf 130304812884109) (lf 6493929530858903093260) (lf 130304812884109) (lf 130304812884109)) (node (lf 9076798002144061571270) (lf 8560081973902582349860) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3506491)) (node (node (lf 3288473615) (lf 126455917625396) (lf 3288473615) (lf 3288473615)) (node (lf 103915996881045) (lf 6936696425724523053070) (lf 103915996881045) (lf 103915996881045)) (node (lf 131407277777095) (lf 127558248792168) (lf 131407277777095) (lf 131407277777095)) (lf 8925921308)) (node (node (lf 14564139161) (lf 119855089664078) (lf 14564139161) (lf 14564139161)) (node (lf 1597507) (lf 8560027921910960783380) (lf 1597507) (lf 1597507)) (lf 8523735143) (lf 15435874309)) (node (node (lf 88858040197222780681601030) (lf 124808529707040) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323589) (lf 122059750555670) (lf 130306155323589) (lf 130306155323589)) (lf 1711436586065690684) (lf 774706005782396958))) (node (node (node (lf 1187973) (lf 810743598760230958) (lf 1187973) (lf 1187973)) (node (lf 97318524510375) (lf 6789149493632830849036) (lf 97318524510375) (lf 97318524510375)) (node (lf 1558312547387064394) (lf 114360349868070) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3277145)) (node (node (lf 1220755) (lf 112158508154934) (lf 1220755) (lf 1220755)) (node (lf 1405154423445192728) (lf 7969741115451901263886) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 7047274569) (lf 10604306462)) (node (node (lf 33537319477261) (lf 981902374833176662) (lf 33537319477261) (lf 33537319477261)) (node (lf 954873085387358340) (lf 990895282047123476) (lf 954873085387358340) (lf 954873085387358340)) (lf 974899) (lf 11543085084)) (node (node (lf 7046766631) (lf 1022418282294476848) (lf 7046766631) (lf 7046766631)) (node (lf 14027432137) (lf 7969741125347505913888) (lf 14027432137) (lf 14027432137)) (lf 3227913) (lf 102265185058846))) (node (node (node (lf 13624254603) (lf 11677581358) (lf 13624254603) (lf 13624254603)) (node (lf 11879702701) (lf 7969840193544191967244) (lf 11879702701) (lf 11879702701)) (node (lf 122610245099679) (lf 1044949474571255856) (lf 122610245099679) (lf 122610245099679)) (lf 3457387)) (node (node (lf 954862087250813060) (lf 963872580610670650) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 33539064504365) (lf 8560172033800502018062) (lf 33539064504365) (lf 33539064504365)) (lf 1958125) (lf 98964972421172)) (node (node (lf 10671546511) (lf 15436071014) (lf 10671546511) (lf 10671546511)) (node (lf 5973286983) (lf 7231844335302459260950) (lf 5973286983) (lf 5973286983)) (lf 2056371) (lf 126450682740764)) (node (node (lf 15637881001) (lf 124809335324742) (lf 15637881001) (lf 15637881001)) (node (lf 14698569923) (lf 999900283083882528) (lf 14698569923) (lf 14698569923)) (lf 3359007) (lf 10604232734)))) (node (node (node (node (lf 1335443) (lf 837764097012875308) (lf 1335443) (lf 1335443)) (node (lf 33538124849165) (lf 999877191997177868) (lf 33538124849165) (lf 33538124849165)) (node (lf 1761367) (lf 972891879459455008) (lf 1761367) (lf 1761367)) (lf 3260721)) (node (node (lf 43433863667727) (lf 837768495059386420) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638464533) (lf 990873291411587086) (lf 31339638464533) (lf 31339638464533)) (node (lf 827491) (lf 14899970110) (lf 827491) (lf 827491)) (lf 3506557)) (node (node (lf 3825410069) (lf 981896877409255500) (lf 3825410069) (lf 3825410069)) (node (lf 34638307647519) (lf 6493974571253223391252) (lf 34638307647519) (lf 34638307647519)) (lf 7315693645) (lf 1089614)) (node (node (lf 88255274378863047984037892) (lf 1022425976996937748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698504387) (lf 846759197478977558) (lf 14698504387) (lf 14698504387)) (lf 7986667575) (lf 819228))) (node (node (node (lf 1171591) (lf 981879285223211052) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488486540) (lf 8559964867118130970636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9076798002144061472918) (lf 990895283120865316) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3350935)) (node (node (lf 9731956877) (lf 98964503232564) (lf 9731956877) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 7969714093854136991758) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 128108608413863) (lf 126452897726492)) (node (node (lf 12550660235) (lf 1015886) (lf 12550660235) (lf 12550660235)) (node (lf 13624729795) (lf 792714902438805524) (lf 13624729795) (lf 13624729795)) (lf 8523735087) (lf 1015815)) (node (node (lf 127004935774371) (lf 1022418281489170468) (lf 127004935774371) (lf 127004935774371)) (node (lf 121509793800333) (lf 1044956069896192022) (lf 121509793800333) (lf 121509793800333)) (lf 1720444884832141374) (lf 95668115193886))) (node (node (node (lf 1253521) (lf 95662746550318) (lf 1253521) (lf 1253521)) (node (lf 131403384938639) (lf 6789194529629104635916) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967087323) (lf 936849889374437424) (lf 14967087323) (lf 14967087323)) (lf 3440987)) (node (node (lf 12013723795) (lf 14227767350) (lf 12013723795) (lf 12013723795)) (node (lf 101716906541208) (lf 936845489046159374) (lf 101716906541208) (lf 101716906541208)) (lf 128108541313192) (lf 86870479323166)) (node (node (lf 1279055281468375052) (lf 14362329174) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 47834057990211) (lf 120956211675156) (lf 47834057990211) (lf 47834057990211)) (lf 111830139851395718072385586) (lf 11677319196)) (node (node (lf 3825606697) (lf 138003474677808) (lf 3825606697) (lf 3825606697)) (node (lf 5839167571) (lf 792721499508572192) (lf 5839167571) (lf 5839167571)) (lf 3178765) (lf 112160789856286))) (node (node (node (lf 1400971) (lf 117659421818926) (lf 1400971) (lf 1400971)) (node (lf 11879686313) (lf 114358605037580) (lf 11879686313) (lf 11879686313)) (node (lf 14967087265) (lf 120958627594296) (lf 14967087265) (lf 14967087265)) (lf 3441009)) (node (node (lf 84023517438318590189256710) (lf 116560715481146) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 68723570860077) (lf 122059750490126) (lf 68723570860077) (lf 68723570860077)) (lf 1941675) (lf 102263507337270)) (node (node (lf 1318945) (lf 1022407284762116108) (lf 1318945) (lf 1318945)) (node (lf 7047159881) (lf 999887088273063958) (lf 7047159881) (lf 7047159881)) (lf 9224480056518695862450) (lf 12482723868)) (node (node (lf 3959808043) (lf 15235514576) (lf 3959808043) (lf 3959808043)) (node (lf 12544308434414017740820) (lf 7969840204539308245024) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3211553) (lf 95669054717996))))) (node (node (node (node (node (lf 286731) (lf 8043591158634331406380) (lf 286731) (lf 286731)) (node (lf 12550774955) (lf 15235530972) (lf 12550774955) (lf 12550774955)) (node (lf 119311307415701) (lf 114359947214880) (lf 119311307415701) (lf 119311307415701)) (lf 3227941)) (node (node (lf 42334217805837) (lf 126455514972206) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959857203) (lf 120960238845964) (lf 3959857203) (lf 3959857203)) (node (lf 1826977) (lf 122058407657532) (lf 1826977) (lf 1826977)) (lf 3391859)) (node (node (lf 711652314142883974) (lf 126456320278586) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 68723570745373) (lf 5903633724897170210836) (lf 68723570745373) (lf 68723570745373)) (lf 1859755) (lf 8926298166)) (node (node (lf 1319057) (lf 124809334849548) (lf 1319057) (lf 1319057)) (node (lf 14027399365) (lf 936839992024809494) (lf 14027399365) (lf 14027399365)) (lf 7852564565) (lf 13690830876))) (node (node (node (lf 172037) (lf 981879282807193644) (lf 172037) (lf 172037)) (node (lf 103915460059277) (lf 6493920523659648335884) (lf 103915460059277) (lf 103915460059277)) (node (lf 122610110881991) (lf 999917875270189088) (lf 122610110881991) (lf 122610110881991)) (lf 3211577)) (node (node (lf 711647915559436422) (lf 98964368638004) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101716973740181) (lf 936831195394785294) (lf 101716973740181) (lf 101716973740181)) (node (lf 57731139018789) (lf 1044949475913433156) (lf 57731139018789) (lf 57731139018789)) (lf 3441023)) (node (node (lf 10268893333) (lf 14227767374) (lf 10268893333) (lf 10268893333)) (node (lf 1548473) (lf 7969714097152671875092) (lf 1548473) (lf 1548473)) (lf 15906480301) (lf 14227767303)) (node (node (lf 6641602578041397330052) (lf 1022425977131155478) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1495254455082893324) (lf 120956345892886) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 1007707) (lf 8456732700))) (node (node (node (lf 204817) (lf 94566456721452) (lf 204817) (lf 204817)) (node (lf 34637904994343) (lf 990879888347234316) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564384981) (lf 990888686185218086) (lf 14564384981) (lf 14564384981)) (lf 3375437)) (node (node (lf 11879456909) (lf 102261292744758) (lf 11879456909) (lf 11879456909)) (node (lf 31339772698647) (lf 7305649321597894688782) (lf 31339772698647) (lf 31339772698647)) (lf 9076870068535266394278) (lf 783713205641134110)) (node (node (lf 102265185779850) (lf 119860995244116) (lf 102265185779850) (lf 102265185779850)) (node (lf 97926090784102505085681668) (lf 936849887495389204) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1657385143260479536) (lf 9060728956)) (node (node (lf 1035920284480454790) (lf 1022413883576811558) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854109071898132620) (lf 738678303980027936) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3416479) (lf 98966650126366))) (node (node (node (lf 1646761) (lf 95665967775790) (lf 1646761) (lf 1646761)) (node (lf 1071952929991475342) (lf 999895883695128588) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832853197) (lf 114361020956720) (lf 14832853197) (lf 14832853197)) (lf 3375461)) (node (node (lf 83418980732527781374738436) (lf 14630469686) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104750433446281258) (lf 846754799432466446) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 893003) (lf 11543814188)) (node (node (lf 34636696838159) (lf 14630764634) (lf 34636696838159) (lf 34636696838159)) (node (lf 127008023044291) (lf 122060555845652) (lf 127008023044291) (lf 127008023044291)) (lf 2007219) (lf 98964368424988)) (node (node (lf 12416524455) (lf 124808529936444) (lf 12416524455) (lf 12416524455)) (node (lf 14430150867) (lf 999895885037305888) (lf 14430150867) (lf 14430150867)) (lf 3293455) (lf 117658348077086)))) (node (node (node (node (lf 1597573) (lf 837764092583657516) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 6124958620587021942796) (lf 11745452171) (lf 11745452171)) (node (lf 134704470204565) (lf 1044923081460006944) (lf 134704470204565) (lf 134704470204565)) (lf 3375405)) (node (node (lf 112711552835723) (lf 918833285130797108) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170899) (lf 1044956069225103372) (lf 12148170899) (lf 12148170899)) (node (lf 14832771233) (lf 1044956072446328892) (lf 14832771233) (lf 14832771233)) (lf 3187075)) (node (node (lf 963857191810515078) (lf 981896874993238092) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916332548268) (lf 936831195797438484) (lf 103916332548268) (lf 103916332548268)) (lf 9224444023323630321834) (lf 12483338298)) (node (node (lf 12013838499) (lf 1022413881966198798) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 7969786155846221561878) (lf 1663051) (lf 1663051)) (lf 16443408564) (lf 639004))) (node (node (node (lf 1220741) (lf 116559775957036) (lf 1220741) (lf 1220741)) (node (lf 103915728511117) (lf 990873291277369356) (lf 103915728511117) (lf 103915728511117)) (node (lf 135804250415255) (lf 6789194542823244169252) (lf 135804250415255) (lf 135804250415255)) (lf 3359035)) (node (node (lf 1187857) (lf 119858847760436) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 6125039686479826386958) (lf 103916265447573) (lf 103916265447573)) (node (lf 108203214782563847118798918) (lf 1044953874765250648) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 94566925828124)) (node (node (lf 10805780629) (lf 117656066375758) (lf 10805780629) (lf 10805780629)) (node (lf 1515681) (lf 6789140490831622602772) (lf 1515681) (lf 1515681)) (lf 1040495) (lf 14630838362)) (node (node (lf 810742502202318980) (lf 138003474464790) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 121509793849541) (lf 936857584211116054) (lf 121509793849541) (lf 121509793849541)) (lf 1711436586065756268) (lf 774706002561171486))) (node (node (node (lf 1253511) (lf 810743595673223214) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 7231862344203410636812) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564368585) (lf 990893084231794726) (lf 14564368585) (lf 14564368585)) (lf 3490133)) (node (node (lf 1204243) (lf 112155421147190) (lf 1204243) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 6789149494732342476814) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1908841) (lf 963857190736281630)) (node (node (lf 119859250872458) (lf 14228095060) (lf 119859250872458) (lf 119859250872458)) (node (lf 117111747322053) (lf 846758097967349780) (lf 117111747322053) (lf 117111747322053)) (lf 958547) (lf 810742494416699420)) (node (node (lf 2751782949) (lf 1022435873809694758) (lf 2751782949) (lf 2751782949)) (node (lf 12322920480632667160590) (lf 999889287967440928) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 3383707) (lf 10603642910))) (node (node (node (lf 9597722763) (lf 8043699246124900122670) (lf 9597722763) (lf 9597722763)) (node (lf 3288719377) (lf 846753699920838668) (lf 3288719377) (lf 3288719377)) (node (lf 14967070935) (lf 936857585955946544) (lf 14967070935) (lf 14967070935)) (lf 3457383)) (node (node (lf 810731505810817156) (lf 1032246) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824107) (lf 120955809021966) (lf 12550824107) (lf 12550824107)) (lf 811051) (lf 918829990421299246)) (node (node (lf 10805829783) (lf 1032292) (lf 10805829783) (lf 10805829783)) (node (lf 1035945575395639430) (lf 6789122477532624715798) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2023603) (lf 116553870131228)) (node (node (lf 15637749925) (lf 124809335308356) (lf 15637749925) (lf 15637749925)) (node (lf 14698602707) (lf 936849888300695584) (lf 14698602707) (lf 14698602707)) (lf 3211543) (lf 86869875130398)))) (node (node (node (node (lf 1204363) (lf 94566321930284) (lf 1204363) (lf 1204363)) (node (lf 33538393350181) (lf 936826797213990924) (lf 33538393350181) (lf 33538393350181)) (node (lf 9002984002601856041108) (lf 8560172043696106668064) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178801)) (node (node (lf 918828891447050372) (lf 98964502659124) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482805) (lf 666610814337318926) (lf 1482805) (lf 1482805)) (node (lf 1712289) (lf 14765654078) (lf 1712289) (lf 1712289)) (lf 3416479)) (node (node (lf 3825410071) (lf 117661435084876) (lf 3825410071) (lf 3825410071)) (node (lf 34638576082975) (lf 8559964871516177481748) (lf 34638576082975) (lf 34638576082975)) (lf 893005) (lf 13690830853)) (node (node (lf 1351717) (lf 124809334865934) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 936849887629606934) (lf 13758980291) (lf 13758980291)) (lf 8523800631) (lf 14362001436))) (node (node (node (lf 188423) (lf 963864886713696300) (lf 188423) (lf 188423)) (node (lf 6936768500368374268044) (lf 6936651388628737638412) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8191327264458147414166) (lf 990893084097576996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3522875)) (node (node (lf 2214731789) (lf 1035926878798266420) (lf 2214731789) (lf 2214731789)) (node (lf 6936804533563976614036) (lf 7231844330904412749838) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 131407277777063) (lf 116557158711324)) (node (node (lf 7969822190145161576596) (lf 119855223881806) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13356277955) (lf 747678906165018644) (lf 13356277955) (lf 13356277955)) (lf 7449927759) (lf 15436128358)) (node (node (lf 88859811084653856798556166) (lf 124809335013408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 990910675344359446) (lf 114912724033677) (lf 114912724033677)) (lf 14020088513050675347516) (lf 6641611579735509680158))) (node (node (node (lf 1253509) (lf 810743598894448686) (lf 1253509) (lf 1253509)) (node (lf 97318524510351) (lf 747674508118507532) (lf 97318524510351) (lf 97318524510351)) (node (lf 190223699632210) (lf 120957419634726) (lf 190223699632210) (lf 190223699632210)) (lf 3342681)) (node (node (lf 12013707411) (lf 117653516173366) (lf 12013707411) (lf 12013707411)) (node (lf 1405154423310975000) (lf 990883187016384526) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 7047258185) (lf 86870479306782)) (node (node (lf 33537050976269) (lf 14362116182) (lf 33537050976269) (lf 33537050976269)) (node (lf 954875284410613892) (lf 999902481301864468) (lf 954875284410613892) (lf 954875284410613892)) (lf 811091) (lf 94566321848348)) (node (node (lf 3288670245) (lf 124808529838128) (lf 3288670245) (lf 3288670245)) (node (lf 14027432081) (lf 990883188224344096) (lf 14027432081) (lf 14027432081)) (lf 3260681) (lf 837756400431480862))) (node (node (node (lf 1171595) (lf 95665967972398) (lf 1171595) (lf 1171595)) (node (lf 97318524526737) (lf 990895281510252556) (lf 97318524526737) (lf 97318524526737)) (node (lf 122610177982622) (lf 990895284463042616) (lf 122610177982622) (lf 122610177982622)) (lf 3285391)) (node (node (lf 1237015) (lf 12482887738) (lf 1237015) (lf 1237015)) (node (lf 33539064504349) (lf 936857583674245134) (lf 33539064504349) (lf 33539064504349)) (lf 1941731) (lf 954862085975212084)) (node (node (lf 14966579351) (lf 126452293927014) (lf 14966579351) (lf 14966579351)) (node (lf 7047028807) (lf 936836693489877014) (lf 7047028807) (lf 7047028807)) (lf 1859795) (lf 442396)) (node (node (lf 1400875) (lf 124809469542470) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 846764695037116448) (lf 14698569875) (lf 14698569875)) (lf 3490079) (lf 86869875327006)))) (node (node (node (node (lf 1597587) (lf 837764097147093036) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 5534689831825006821388) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48934106488855) (lf 120960239009824) (lf 48934106488855) (lf 48934106488855)) (lf 3309873)) (node (node (lf 81604190059559036492267526) (lf 837768495193604148) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64325255864357) (lf 999880490666328078) (lf 64325255864357) (lf 64325255864357)) (node (lf 843875) (lf 127558247841854) (lf 843875) (lf 843875)) (lf 3539325)) (node (node (lf 5972893717) (lf 126457528238156) (lf 5972893717) (lf 5972893717)) (node (lf 69823216672815) (lf 6789122476433113088020) (lf 69823216672815) (lf 69823216672815)) (lf 7315693613) (lf 9060728910)) (node (node (lf 88255274414891845003001860) (lf 124808529608724) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698504331) (lf 936852086652895254) (lf 14698504331) (lf 14698504331)) (lf 16577781975) (lf 8456536092))) (node (node (node (lf 1237127) (lf 11543543852) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 6493974566855176880140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9076798001593970114710) (lf 999902482375606308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3547567)) (node (node (lf 10805715087) (lf 918836583665713206) (lf 10805715087) (lf 10805715087)) (node (lf 9002857884217955877012) (lf 990879888481452046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 135805726941351) (lf 229381)) (node (node (lf 14698143883) (lf 1032270) (lf 14698143883) (lf 14698143883)) (node (lf 14161600707) (lf 936845489448812564) (lf 14161600707) (lf 14161600707)) (lf 7449731119) (lf 1032197)) (node (node (lf 127005338443943) (lf 124808529739812) (lf 127005338443943) (lf 127005338443943)) (node (lf 130306960629901) (lf 1044957169407819798) (lf 130306960629901) (lf 130306960629901)) (lf 1720444884832075838) (lf 783713204902936606))) (node (node (node (lf 1384593) (lf 954858784151748654) (lf 1384593) (lf 1384593)) (node (lf 792729753094504590) (lf 6936768482219049484300) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14832853203) (lf 990893084902883376) (lf 14832853203) (lf 14832853203)) (lf 3473755)) (node (node (lf 1466515) (lf 116556554731574) (lf 1466515) (lf 1466515)) (node (lf 1531963) (lf 990888684574605326) (lf 1531963) (lf 1531963)) (lf 128108541313192) (lf 783720902088310828)) (node (node (lf 1302559) (lf 14630551642) (lf 1302559) (lf 1302559)) (node (lf 56630687948871) (lf 122055723302932) (lf 56630687948871) (lf 56630687948871)) (lf 2023669) (lf 95665833492508)) (node (node (lf 7046832169) (lf 1044959919931719728) (lf 7046832169) (lf 7046832169)) (node (lf 6107603027) (lf 7231916398394055458848) (lf 6107603027) (lf 6107603027)) (lf 3195149) (lf 918821193858514974))) (node (node (node (lf 1663115) (lf 119858445107246) (lf 1663115) (lf 1663115)) (node (lf 11879686289) (lf 120955674804236) (lf 11879686289) (lf 11879686289)) (node (lf 14967054545) (lf 122058139222072) (lf 14967054545) (lf 14967054545)) (lf 3457393)) (node (node (lf 84023517546408279848181766) (lf 8043744288718243676218) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 68723570860061) (lf 1044949472289554446) (lf 68723570860061) (lf 68723570860061)) (lf 2056431) (lf 112159112134710)) (node (node (lf 1297054836638023696) (lf 1022413881831981068) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 13490512069) (lf 8560009908611962896406) (lf 13490512069) (lf 13490512069)) (lf 2007157) (lf 102262903357468)) (node (node (lf 3959775267) (lf 15235530960) (lf 3959775267) (lf 3959775267)) (node (lf 119311307530389) (lf 990895282852429856) (lf 119311307530389) (lf 119311307530389)) (lf 3244321) (lf 783720901484331052))))) (node (node (node (node (node (lf 548875) (lf 98967589650476) (lf 548875) (lf 548875)) (node (lf 11611234443) (lf 127558584336488) (lf 11611234443) (lf 11611234443)) (node (lf 134704738771093) (lf 972865486348337184) (lf 134704738771093) (lf 134704738771093)) (lf 3326245)) (node (node (lf 81000833945388945089052676) (lf 11677958190) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959873587) (lf 122059750473740) (lf 3959873587) (lf 3959873587)) (node (lf 14832836817) (lf 120960239239228) (lf 14832836817) (lf 14832836817)) (lf 3424627)) (node (node (lf 7895918115861830975622) (lf 12483264570) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685107381) (lf 6493929535256949604372) (lf 12685107381) (lf 12685107381)) (lf 2056395) (lf 1089590)) (node (node (lf 1335331) (lf 124809469067276) (lf 1335331) (lf 1335331)) (node (lf 14564270277) (lf 7969741119849947774998) (lf 14564270277) (lf 14564270277)) (lf 7852564533) (lf 112158508154908))) (node (node (node (lf 303109) (lf 11543363628) (lf 303109) (lf 303109)) (node (lf 103915728511141) (lf 6789068428839538032652) (lf 103915728511141) (lf 103915728511141)) (node (lf 135804653084887) (lf 8560262115688654241824) (lf 135804653084887) (lf 135804653084887)) (lf 3227961)) (node (node (lf 783705509597364358) (lf 116560312827956) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103915996995733) (lf 990874390923231246) (lf 103915996995733) (lf 103915996995733)) (node (lf 107598678076771388835266596) (lf 1044949476047650886) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473791)) (node (node (lf 10805780631) (lf 116556688949326) (lf 10805780631) (lf 10805780631)) (node (lf 1548465) (lf 990879888884105236) (lf 1548465) (lf 1548465)) (lf 15906472108) (lf 14362001413)) (node (node (lf 774711505958748292) (lf 124808529625110) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12249124496039062568972) (lf 122055857520662) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1007675) (lf 6641602572536254922782))) (node (node (node (lf 335889) (lf 810743594062610478) (lf 335889) (lf 335889)) (node (lf 26941189316623) (lf 999887087601975308) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441764505) (lf 999895885439959078) (lf 119311441764505) (lf 119311441764505)) (lf 3457357)) (node (node (lf 14026940557) (lf 12482723894) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 999889286759481358) (lf 34638307581975) (lf 34638307581975)) (lf 8781695141208057757862) (lf 86870344515614)) (node (node (lf 119857371824266) (lf 981901275455766612) (lf 119857371824266) (lf 119857371824266)) (node (lf 97926681079912863791333380) (lf 7969822183543728963604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 202317522370608) (lf 86865042718748)) (node (node (lf 1035923583082487942) (lf 1022418281623388198) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8707854107422429315212) (lf 936838893184253984) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3449251) (lf 810734802667208734))) (node (node (node (lf 7379454317793767374980) (lf 102266258800686) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 6936804511016068513804) (lf 1450033) (lf 1450033)) (node (lf 121510733455565) (lf 120958090723376) (lf 121510733455565) (lf 121510733455565)) (lf 3424613)) (node (node (lf 83418980840614172431630340) (lf 819254) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104751532957909034) (lf 990895281644470286) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 892971) (lf 810743599364210734)) (node (node (lf 1288063580436160534) (lf 119855224160346) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 963880284776317062) (lf 1044956069761974292) (lf 963880284776317062) (lf 963880284776317062)) (lf 2056439) (lf 98964502642716)) (node (node (lf 15637749927) (lf 1022435875286089788) (lf 15637749927) (lf 15637749927)) (node (lf 14698586323) (lf 8560081971703559094304) (lf 14698586323) (lf 14698586323)) (lf 3195157) (lf 119857371365406)))) (node (node (node (node (lf 1138823) (lf 94563234922540) (lf 1138823) (lf 1138823)) (node (lf 12550758563) (lf 6493893502061884063756) (lf 12550758563) (lf 12550758563)) (node (lf 9003002018649834406084) (lf 7305793446681575456800) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3457325)) (node (node (lf 112711552868493) (lf 963869282075590708) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550824099) (lf 6124985643284297842702) (lf 12550824099) (lf 12550824099)) (node (lf 1810593) (lf 114362363183166) (lf 1810593) (lf 1810593)) (lf 3219847)) (node (node (lf 1253401) (lf 13690847308) (lf 1253401) (lf 1253401)) (node (lf 34638576148527) (lf 7969669061156398088212) (lf 34638576148527) (lf 34638576148527)) (lf 1941613) (lf 112159112151116)) (node (node (lf 11476983971) (lf 1022425976594284558) (lf 11476983971) (lf 11476983971)) (node (lf 5302231115) (lf 990888685111476246) (lf 5302231115) (lf 5302231115)) (lf 2023543) (lf 8456355868))) (node (node (node (lf 1351813) (lf 8043744281021662281772) (lf 1351813) (lf 1351813)) (node (lf 103915460010125) (lf 999880490532110348) (lf 103915460010125) (lf 103915460010125)) (node (lf 118211661586583) (lf 936845490522554404) (lf 118211661586583) (lf 118211661586583)) (lf 3391803)) (node (node (lf 1140973581) (lf 981883683269722164) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 6493974567954688507918) (lf 101716973625493) (lf 101716973625493)) (node (lf 108203214782563847118798886) (lf 14899970256) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 98964972404764)) (node (node (lf 12416393365) (lf 117656200593486) (lf 12416393365) (lf 12416393365)) (node (lf 1450145) (lf 7231862348601457147924) (lf 1450145) (lf 1450145)) (lf 909391) (lf 819205)) (node (node (lf 1368103) (lf 124809469149206) (lf 1368103) (lf 1368103)) (node (lf 121509793849485) (lf 972891878788366358) (lf 121509793849485) (lf 121509793849485)) (lf 14020088513050675347516) (lf 94568603549726))) (node (node (node (lf 1384583) (lf 8043591159733843034158) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169870) (lf 936838891842076684) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564368537) (lf 8560118003799113007142) (lf 14564368537) (lf 14564368537)) (lf 3424599)) (node (node (lf 1543675923) (lf 981896874993221686) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 6936723447322287325198) (lf 1515577) (lf 1515577)) (lf 7047274597) (lf 981871589245796382)) (node (node (lf 18143888187405) (lf 14228111444) (lf 18143888187405) (lf 18143888187405)) (node (lf 7822338331541218279556) (lf 7231970434992514236436) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 958515) (lf 837764092583575580)) (node (node (lf 3288670247) (lf 124809335062566) (lf 3288670247) (lf 3288670247)) (node (lf 1504262753983479822) (lf 6494001599448057430048) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 3178761) (lf 86869874753566))) (node (node (node (lf 1155211) (lf 918829989817319470) (lf 1155211) (lf 1155211)) (node (lf 11215841098488869093392) (lf 7231970430594467725324) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967070879) (lf 972891880533196848) (lf 14967070879) (lf 14967070879)) (lf 3359083)) (node (node (lf 954846693886673028) (lf 8456732726) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126003273486450858) (lf 122055320649742) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 614443) (lf 954858787440328750)) (node (node (lf 10805829775) (lf 8456732772) (lf 10805829775) (lf 10805829775)) (node (lf 1646665) (lf 6936696430122569564182) (lf 1646665) (lf 1646665)) (lf 2056419) (lf 117653515976732)) (node (node (lf 12416589993) (lf 124809469526084) (lf 12416589993) (lf 12416589993)) (node (lf 14430134467) (lf 7969822190140798730272) (lf 14430134467) (lf 14430134467)) (lf 3293463) (lf 126454441230366)))) (node (node (node (node (lf 1335435) (lf 94566456148012) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 7969633027961332547596) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002017000365523092) (lf 936857584882204704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211569)) (node (node (lf 918828891648401540) (lf 837768491972378676) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538930286629) (lf 936830095883141134) (lf 33538930286629) (lf 33538930286629)) (node (lf 999920078052524192) (lf 14899871806) (lf 999920078052524192) (lf 999920078052524192)) (lf 3441021)) (node (node (lf 5972893719) (lf 119860458373196) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705583) (lf 6051252713483388846100) (lf 69823216705583) (lf 69823216705583)) (lf 892973) (lf 13691297868)) (node (node (lf 55528894341157) (lf 124809469083662) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698520779) (lf 990893083158052886) (lf 14698520779) (lf 14698520779)) (lf 7986798679) (lf 117656200593436))) (node (node (node (lf 319495) (lf 119858310889516) (lf 319495) (lf 319495)) (node (lf 8707709976289488486564) (lf 990874390789013516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9076798002144061571222) (lf 8560118002699601379364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162431)) (node (node (lf 3288473613) (lf 12080611380) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 7305631307199385174030) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 135805324288199) (lf 117656804573212)) (node (node (lf 12550660243) (lf 819278) (lf 12550660243) (lf 12550660243)) (node (lf 13624713411) (lf 990883187419037716) (lf 13624713411) (lf 13624713411)) (lf 7449927727) (lf 1015813)) (node (node (lf 88859811120682653817520134) (lf 1022408385884373028) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510062301325) (lf 999917874599100438) (lf 121510062301325) (lf 121510062301325)) (lf 1720444884832141422) (lf 6862972508620426952734))) (node (node (node (lf 1384581) (lf 837765192095285294) (lf 1384581) (lf 1384581)) (node (lf 97318524477583) (lf 936839991353720844) (lf 97318524477583) (lf 97318524477583)) (node (lf 190223699632202) (lf 122056931262502) (lf 190223699632202) (lf 190223699632202)) (lf 3359067)) (node (node (lf 14161191059) (lf 119852807864374) (lf 14161191059) (lf 14161191059)) (node (lf 12416622761) (lf 999890386271125518) (lf 12416622761) (lf 12416622761)) (lf 15638249672) (lf 86870345105438)) (node (node (lf 1279055281669775380) (lf 126458199326806) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 954875284611965060) (lf 8560136008302017871892) (lf 954875284611965060) (lf 954875284611965060)) (lf 811059) (lf 94566456066076)) (node (node (lf 3825541157) (lf 1022435874480783408) (lf 3825541157) (lf 3825541157)) (node (lf 114912656949392) (lf 6789194540624220913696) (lf 114912656949392) (lf 114912656949392)) (lf 3293449) (lf 837756400565698590))) (node (node (node (lf 11476787339) (lf 116559910174766) (lf 11476787339) (lf 11476787339)) (node (lf 11879702697) (lf 999902480764993548) (lf 11879702697) (lf 11879702697)) (node (lf 14967087321) (lf 999902483717783608) (lf 14967087321) (lf 14967087321)) (lf 3375473)) (node (node (lf 47832447049751) (lf 102262903521338) (lf 47832447049751) (lf 47832447049751)) (node (lf 68723570860085) (lf 990900779202691086) (lf 68723570860085) (lf 68723570860085)) (lf 2056429) (lf 12080685108)) (node (node (lf 14966579343) (lf 1032316) (lf 14966579343) (lf 14966579343)) (node (lf 5973286981) (lf 7969714098252183502870) (lf 5973286981) (lf 5973286981)) (lf 1859763) (lf 8321941532)) (node (node (lf 3154485291) (lf 1044959921408114758) (lf 3154485291) (lf 3154485291)) (node (lf 1744981) (lf 7231970441589584003104) (lf 1744981) (lf 1744981)) (lf 3522847) (lf 783720896786710572)))) (node (node (node (node (lf 1597603) (lf 112161729380396) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651596) (lf 5903624713299868942348) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12618104419557713788950) (lf 122059750637600) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3424565)) (node (node (lf 96216999387275) (lf 8043699249423435006004) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538661720085) (lf 6789077437138304417806) (lf 33538661720085) (lf 33538661720085)) (node (lf 1892579) (lf 936857587298123844) (lf 1892579) (lf 1892579)) (lf 3359103)) (node (node (lf 3825475609) (lf 13691224140) (lf 3825475609) (lf 3825475609)) (node (lf 69823216672799) (lf 6936696429023057936404) (lf 69823216672799) (lf 69823216672799)) (lf 8389501005) (lf 116557158842452)) (node (node (lf 95119098552483) (lf 1022435872601735188) (lf 95119098552483) (lf 95119098552483)) (node (lf 981896882577490058) (lf 990895282181341206) (lf 981896882577490058) (lf 981896882577490058)) (lf 16577773782) (lf 15435874332))) (node (node (node (lf 1368199) (lf 126455380754476) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 6936696424625011425292) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12691760790363645214744) (lf 122056797044772) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3178821)) (node (node (lf 11879456911) (lf 102259816349750) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424645268) (lf 999887087736193038) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 131407143297191) (lf 1089564)) (node (node (lf 14698373279) (lf 8456732750) (lf 14698373279) (lf 14698373279)) (node (lf 8338874188302428700867) (lf 990888684977258516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16040911023) (lf 1089662)) (node (node (lf 127005338427555) (lf 1022435873675477028) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854109071898132676) (lf 6493992592248802672672) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 14093884496544902529086) (lf 783713205037154334))) (node (node (node (lf 1646737) (lf 963865983540707374) (lf 1646737) (lf 1646737)) (node (lf 1071953480082866342) (lf 792710504392294412) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14832853195) (lf 8560118009296671146032) (lf 14832853195) (lf 14832853195)) (lf 3490139)) (node (node (lf 1728659) (lf 981902372551442486) (lf 1728659) (lf 1728659)) (node (lf 94905178124558541550665770) (lf 999895883829346318) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 128108541313192) (lf 810742499852582956)) (node (node (lf 18144022421519) (lf 119855223963738) (lf 18144022421519) (lf 18144022421519)) (node (lf 118210990497987) (lf 120960238911508) (lf 118210990497987) (lf 118210990497987)) (lf 2056437) (lf 95665967710236)) (node (node (lf 7046897705) (lf 1022435875017654328) (lf 7046897705) (lf 7046897705)) (node (lf 6107619411) (lf 936845490254118944) (lf 6107619411) (lf 6107619411)) (lf 3244301) (lf 10603839518))) (node (node (node (lf 1155085) (lf 981880384600621102) (lf 1155085) (lf 1155085)) (node (lf 797232803100295312) (lf 122055186432012) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1827033) (lf 120960239206456) (lf 1827033) (lf 1827033)) (lf 3482023)) (node (node (lf 118207768879251) (lf 117660227125306) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538661785629) (lf 999917874062229518) (lf 33538661785629) (lf 33538661785629)) (lf 1958091) (lf 8926117942)) (node (node (lf 1297054836503805968) (lf 1022425976460066828) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14027399367) (lf 990882088041611286) (lf 14027399367) (lf 14027399367)) (lf 8389566565) (lf 102263037575196)) (node (node (lf 3959775243) (lf 127558584238184) (lf 3959775243) (lf 3959775243)) (node (lf 121510599237829) (lf 999902482107170848) (lf 121510599237829) (lf 121510599237829)) (lf 3277089) (lf 783720901618548780))))))
set_option maxRecDepth 524288 in
private def p21173 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x344445680f508ca228424587630dee04fc0a187c50b8e0c244038095010a2a1a2e3c5cd1a82321207acd11115a16ac37c86f701ea142c107821108c20504177c3f3004103d668888ad0b561be437b85c705de0c9445c80f518b2326c64082c11121171e2d58579051e171c23045cd8ec60bc468888ad0b561be437b88b9116e168c2968513060a201c102813f05de1f142bc828f1a4a171c34f84610b9a118c69e48a78b02229a349c5c50d2517262d283910a3e172232bc5a51a7e195c6934d319a62193a6a8c3e5086d353e2b28579082534462d288b71a7e22e469385130a5a195e32b85b70b9a15246884d4d8d42195a693c5a508ae11542748d269a9708146a4c5ab05dd16f62d185bc9a8f16ec4484d458a7216f269ec6911a7a229a6a1c09b15dd16ee2ca85ba9a7f168434f86a30b9a171434886591a7d2146428831b11213506448831f117133ee0248cfb05a934fe22b845509ca15342d64d3d8b0216b269dc31f112134e606c810c9a6f22e4448852d0b2a16da695c4570726228a21dc5211a5616da1f5c3e907d6008221ac43b0ad610d269ac53b0b46165418e85b89a6706c462a4d318d161a92697c5a30b2214cc2dc4d2d83e21372258c49d096134ae34285b28387127c25181c28cdf173433784f08cbf13c434886a10cdd172e2e5865e9a3f147c689c5a3197a16b4664c6910b9a195c34f8cc8997b0e4c29c85a30a9215342db84bf08a522ce34a86588b8f01f40a0839b00410e661cc8395004112fe65e8658893300740a340f5835e03d4102820b100e214429685a30b8e16f4681824281eb03d445085150a5a168c45888b70afe344c25e40f59166201c2d580f5035e149424c84bf0a1a0e5c45644bf91460e4c29685a3097a1a8c2e284be916714b425e88a31a3e22b41c986a30b8a168c25fc65908ad12662968499093e22c44598591099e12fa694c5bf0d49349e2a885b69a3f145c29685a3027e1f143b188b7060a347c34885cd0d3e349666a88909a47128425180209a3f16cc45b4d198b2616da68bc6990c8f19fc32344bd897a16da68ac517071e02141d246798d261a5433c4d0b89b219da675c52519d5172635185c50cb21a7c2e686910b9216b2335c52d0cd3168c2dc46138416098207ac8b90cd203d442885c7863a224207ac0f5117212f429481af037a22cc2db86a50b8e19ac309466989e603d445b862f117212f42d085290a0219a4290880718320bc42dc85b10d0b341c34f466989e603d40f088b70c5e22e425e85a103c614a428085b90d3e173434885af05e208dc40383050ec518be2bf88b08c2714a424e8d168b93153422c45bf8d1619aa121c1f704d2093207ac1af1a2a03d442881bf048622e225fcd0b095d090e4598591093a14a42db86a50b8e19ac68b40f59172228c07a88ad0726345425e82430b4a06440c585290a0213f40d78891063a16fc35385c90c2612fc12681fb05de226225fc50109e6099c1348d1e897b1654448424381ea22b42948242887b13c432e867f0ce5090e17885b70d3e1a8c2e685c50d22196445b85a508a615342d840f59a2a006c29481af0cd222cc25f84bd0a7e214445188b9112234642d1859501ea16fc34f86a70b9a172433b86130c9211bc3e2809b048609421ecc28705bd090e27384ef0a8e090c1e740f5912216542d18d190a5216fc35186a50d5217142e385cb0c5e1a1431085f501ea0f641f683e71152229c45885850936156c1438d2281eb224407a88a9087a348e44c813f0f8a026c690c0f702d510f60fd828705cd03d644886f9086610f409580f5020a0b3409f8287113119a633485991121347e11b88069a3b144c68dc5a10b5919a624e8529035e19a468bc4af099e22c2334c6690b9a345a68cc321062e1f1409f88988b6f168c2db4d17916219dc29484cf0a22150a68ac6f91a01344e34f85cd1a231a442d64d0b8b46342a686c453074a343432b4d0f8d3e343635086449a1719ac2e386a50b6d342632b8d078d421a42682c67f0c25340e309867f0d4d34060e0853f038933fe01f81c10a7e336267ec2d3009233ee31485d58cea175215fc33506d10ad601781e1031606a206bc2b50aca0afa048c02b045a024206ac0d701aa15ea67cc28905dd33de1bf83d699eb15b42bc8432982f305c60d4cf398360dec6104c1786e6305a678c49f097e1432677c18b034d30660f181e1046d305660b83711821303e6078c1906e23052607c37506f2303a676c37d06fe0efa675c5ab040a1432674c0d301d9339e0ed82d099cb034c09780ec99c701041c1806699c3034c15780ec99bf336c0498525046d33761c584de99b700ac04846038d1e180a66cc1e1007e062c0e24cd787a6019a2dac5cd0d2216d266ac5a30b2a0c7c2df4cd38716019a668c139027a0082667c6a10c5933362d182870b2a0b9c66285b8997b171435142218a4608822c3c49b0b0e147465e4ccb85120af2664c5a30a720e4c2db855108a5059e07b8166998f160c29083010b5d33062d18cc10b9a1a442d885490a9e16ec1708cc58d46330e34a862e9983168c316869f05c2154c2dd4221810a088265fc28505bd32f60cb84a699770e2426f4cb98b46195c32c85cd0b8a1a4435185ad09c616da338c4f10d461a543384cb7850e0b9265ac5a507ba114a26cc6a10d3d135e26b806509b1) (ReplayFast.packedGroup 6 0xd442084db387ca104a6d8c34b081d36be14482b8976f34e45dc4aff976e057c57f4dad846214326d5c127020910ee182843a8cfb0c6433e4da987ce119c0a186889b4f0a242bd4da58b961aa43354da38a3215fc68d40ab80ee02aa6d0c2051b35367e107821107d536760d082368b5b0f742d64cc1872e33026cdc30719f1364e65c845909ca13a46c94d998d0a16da2d6c5810b5a32e422c86a31b3134c6698841e9b3313a42db4d97802e0a4a6cac4cd06b2130a6c9c5b71b231a8c3498d1a9b1f0f9c2074d8d8d0a16ba6c5c53f0985192e071830307f616bc325869a9b13149c2864d87866a0d9a6c2c5af196e0b826c1c5191a2508361f2840e813f083404f82609b03079c0e04d7f8b0234326bec0d91af704a40824d7983e6137a6bbc6090ba135d61058d489ae701d40554d7181aa03b26b7c5210b5d16b645986930b591be603a86f89adb01d40524d6b84f209dc0334d4188ce0f9c2304d0d8a3e346a683cd091a35338665b82e299bf03040544ccd87221162660c46508c132fe1c9845898b309f413d80668d430364082469588da0fb4230468f817e02a2346c33506d51a2e1c88cb48d130a4462c408b8046022a341c5a51a1910ee2d0843a8b5b16842d6467f8056337a229c59708a519f617e8cc08ceb0c4c66644af893a12ba331c5a7197d198601a8d408cab1274344464d8b46341a20cc0270831090e29882428b77168c2dd4641825e3382171c5a705c512b624e84ac8337009c0cd419d804e06720ccc02703310d1e0148346868b00a41a2434980520d22044c0230111021e011808681f700d407d40fd806a03f207cc03501f1039e01280e6813b00cc04e41b5806e06d20dbc037036d06ce01b81b281cb0094072455b8d42156a2f9c6a10be518f633a86408c1719d430545e18cea178230dc6750c35184631e86108bef18f42fb464b8cc619322fac6630be917c633185f089e319fc27846438cfe19f230fc68b0c3d18ee345864a8c6f18ec321461d8c761952304c6610c39002e347800a8b831a342e045d98d1a18da2ebc68d0c11156e341855a8093176402445d18bae01222e7c5d10091170e2e780488017170c00546358c6a18f435586688cb31a8c34a865908b135162d18d4485bf169c16f42e78b4e0b9a170c5a705c10b962d382e48b6716842d944578b4a115a22ac5a508a911662d28458894f126c2534d658082359203cc03b00f134fe01e8d3e8df300ec37c4d278082349a67fc1e119fd340601f8d008123031404842bf80820afa69cc03d1a7135a629c8d1899f316ac67c4cef83c233ba672c02d19c933a60168ce899bb07cc66e41c1807e07020e2c03f0389072601f81c886d701041b5436d80820db21b4c04106d10d9e0208366838f00fc0e341a7805e069a230c5a908c102560158094812700ac04941938946064a19fc4a1067d03c601680f081df00b407740ed805a03b2053c03b014d02ae01d80aa8997127c2654107807a041a084c03d0211043601e810c821700f408540a9807602a2051c03b0145029601d80a4812f00ac04b4105807a0412079c02d01e5132624f84c8898f127c26344c5893e1312261c49f0985069601781a4835b00bc0d641a9805e06a20d5c02f03550d460188350869f00c41a7435580620d521a9c03106a50d5e0188356998f16846634d638b42358a0e1c03f038517062e0800a9acf116c0a4433d86d6128419e857a87e31414108820f0af60fbe1f783f1004112be29984ae9acb0cec1b4407980f2029210ec51d032e08726b1c5a50b46259a6b0c38f079d357e1f2841496b729f45ad814f18112a2e5b2814f151516d62d085b48b33127429b8599036212ba324c5a10c9135762bf85190b5f16842d7460f8cfe183a6adc393196916c62d085b0997f07ec65f4d0787be1152324c5af0b73341c2dc462d8cfe19222dac5b50c5935662d381fb061e0b7a6abc1cd13a1354e6a98048811701246a9808a8d1314cc25645d38d12174c02446678cce1a2c34b4d558252019a69dc17d1a7611022f5c68d0bd5179e34785e69aa717742e84d518bfa05fa6a3c61d0cc217926a0c0cf01f534fe09581049a7b0c7443446059192181447746218d161882343c68b0d0e156a328c6890ca1178e34685e29a77194434485fc9a6f0c3c47745dd8d1e1772695c3130c0b0c5c43144438886175602485d50ca5052e34486048293052c00a81488b5b32d42c084e50b59349e1f6833d06cd10660ea8198882310442b184189a4b0cf419a840e8d3f169c18985ba859b166c166464f8d16193a336c63d0c6912f633f866c87b3169c18983d881eb34dc34f86a10d2222e407a8899097a22da2dcc69f0c5a168c2dc855305bd32de66786908c5f099c12f45c58b4e32da25ec5a70a1e18bc2d640f5914614e407a86590b8a1a8c25e48919a762242688c5910a6616da448c5a31a8d1be605f80a4859b03dc166445386ba12b207ac8b70b4603d4229845b115a115c27284e90cad114e2d180f51a56114c45687c508da224418f86f8990334fc6934c598aca0a3c207834b004122a65ad815118111be645487c50df2224469c88a181ee2e92229c0f508de11c445188ad11520e4c1ef8452900f175402446278d12189a315c6610c5519ce2228d50897712ec26e45cd8a5a195a2e3c52d0b6d13c633984f081eb)) (q (ReplayFast.packedGroup 6 0x147c1c883a2868b18f41a24da78b56369a789c38f07453c46250849f0aea15a4219826386fe0da212ec2630a020972127c531049d3c3e10082731d2a08ea2fbc6a3198636f20b3c1670bee1aac66a4f019e020efa785c4a106a505a67858168817b02f46b64f0d9bc2059c785c5f50d513c2600c801d02893c1e0618f0580de336a781c1fb0ce93c062928cdb0781388e0888e229dff007477f4e2581be3892764c06b015e021a329c8070ca6110211fc0c71d91029606080a4846b08d427d823e9dff10ac1b34efd80b60b6a77dc16f1c1d3be67078dd88c7b18f421f413382660b6a77bc3bb01253bd606180929de702f40524ef1866a0df41a745ef8c5617ba777c16d02153bb606c81089dd701b405d80928db707b467146d78db61b5c0334ee980de19fa201c0d3080538ae01c8e2a8563035407742a385620a8c2bd442982ea10a2773c33706a136ee15181a880e70ab4672407180e201cc2864429885236ea772c38906a53a260f08e889c3b034c70e42598176336a12ac25504b21432771c17502153b8610b80888977018403184ba9dbf0e242704edd83ae0b0c16844038262100a752c0b91d4901de03b8255014d361e1be8d8699a703246694ed7883a26c2760c0751a45270e28289c2932302c44c84d5789b219aa4e1c23d1dae08ea4dbc111019e03e248ec49f1d820d0c267891c833326dc6ab89c2801300240cc4edb853e37f276cc0bb00da028a76bc4a31c153b5603281a89da70fe47604ed1824a03440774ecf91ce3b3626788e89d97127c26b4ec9876e024a4dbc1d903a626da763c0b513013b161578e9c983301b405349dd983207124e2c9c513ba073c4e849c583ba074c4e2442587021092318c4f10c620b92761c113023226a4749899e9d83127c4a5c949099e252a75fc0d301e13a4e0928e929d7b178c04e4e9d89463a7275dc11301f53ae601c803513493ade2b48575093e12841b484389d6b13bc22c4e2f894607b40d446b180de38ba22ac3df08a90ffe25083ff06a5109624f84a1084a0daa357c6af0d62019a1d8c3b11d670e141a84e99805a3a62758c49f1d5f1e6c267879e9d5b1a8c755ccc305c1185e0268ce88017002c30b4ea9930a053c4d04ea7838a097a752c5d31d1d3a8e6bb826e9d430ad412f4e9f827a04e46914e9d83d606a274dc11903a638c274cc0d300de348a74bc39308ad3a461c18e908bab175421f4e9589e613ec130429383220a4a70dc12b1c353a4e06880ec9d23079c25d4731894a1cc231ec63d0ca510be21784310af53a3e2fe817c9d1b07940e24e8b81a204940844e8983160692743c0c519b53a160d482b503da1312741c28f041e35226c0c4cb1b02130a6d4c4671b513a06292823c9b53003414485790aca36a41a584171cff04c467442ef8a16083c17784609cfb16543344e7b8b3a0fc26f2c49f0b3a379273cc4150776104a6f2c3e51bc9364e2c983df1b2539de6c685b69ce70f7c7394453893a114a559c165156539d668484589ce7346c6848cbe825304a40854e718d32190c2a14e6f80b60412736c3ed086506860d08e4e9aa3174c6a84e6b9b2235a2734c69109b23442733c46d198139962ee86169cc719a427582de9cc316742614e5f83da06b272ec35d1ad21a9c31683ca9cb732fc2e5869b0b65396626682670a89395e1cb839b06a1059e18f81669cab15b415b4e538a2616ca728c46d0865393e1448ccb056e04bc0774e4d8a26346c2bf88828d0318443404e4b847e08ec0d082070041392617e85b29c8f160c17b85ae9a17342c2db43f18b560fc2722cd0b0a85390e2c08d1a81ff006c00a80ff1bfd06ce12581b29c830a6c0cc4e3f841238f60df8e3b8a7e097a71cc1451b8e028a073c3f9019e039a1e4c4f309fe0f0a1e0c3c909f20f026ebc3bd075e143212dc25b1bad38de09481e505b538d62f585d701f206cc0ae8241014538ce25983689c6302d40118035019e173c2f380e5829e0392717c05b012535061cb8d409c5b15742b584129baf14946eb4d3f81b234fa715c3750ba538a616b83309c4f037403782e90299389606e857a9c47033c0724e21831a06a270fc1e10381387620280ee9c3710ac0844e1981a603ba70bc06f0125385603084e09c2701ec0a341b7836e175c3004e11866a0d4a201c40301dd383e03680bb014938363348cc5998a0b7a705c1e9035138260f581a69c0f02cc0588bde9c0b00940148027165d380e4f889cd0956280a700c3df07b6251a2c4c8b90b12253a6ffc3ef086d192e2c1864a8cab16446978d290ca91a361be868c9bfb06240cc4dfb8452069a6fcc5210b6537de09880f29beb1a142d94df38d0a16c26f8c0bd015137be03781469bdb01d40a34deb8a7619a26b7c5811add0e9e1c883a69bd3147c2d944e989d211626f3c1f71b8137962c5857a9bc7038c0ad4de1863e16ea6eec3211bb9377e17b86629bbb14ec2de4ddb8612352a6ecc20104c1375e100850c87bb0f7422a43f185120fc467c4dd585d215ea313c6190c4e0b526e9c59d0af537462908d1a9b9f14e466a4cb98a02366a640c583197232026e6c1250209166669485989b9713342624dc984ce37026e3c20b1b3537161818dc38b0616c26e0c09b0a7a093a2adc55b0d2136fe2aa84f09b7b0a1c1704dbb8256042a6dcc1e5038d36de02f83509b6b) (q (ReplayFast.packedGroup 6 0x3e562c08f94868f0de41a34b99829e2e626d4c0131b5103fe02680fe9f73164c7dc4dd38b52374a299c5910a6536ee0c68dba9fbb0b5c7ee4fc384e63f0a7f1c05d09c116d62da8dbc9fc33e2405f817895172a2c61447bf86221efa7efc38708a13f760f680d69fb3018c7ec4fdb86220b9a040c52f01013f6602d83d69ab332dc6ac4fd7850e0c441704fd5861e21523c7cd5b0f1d35661438d589eaf14547ab4fd3866a0d4268cccc3116634627e8c52d0a85208628a88209ccb39941374fab88e63eaa7e7c3131d693f162c5840f08260d347e24fcd82a22c427e5c06f00413dde2098417089a0d4228dc51f1eed13c624d851b0b4e14ec0fd84f094fb30240a98a7c9f93054c1d24fc7870e105a7e2c0eb00cd3f0e100823689d319b435586330b960f7c27486689f83167415f4fbf87ca111421a84370aba167415f84148aab155422c4fb98a7219a21ecc28706260f442d783d91f713ef617a88529dfb017477e4ebd8a763c0a6f3c2691bcd0f362ce843681030e3c68a8f570a860e940ee84cd01060204730826f06b2185475e83cc9ed316741f68f6906ca12242194fab87da16a42ce8dd31f5610ca7d4c05b1f513eee0fb82691eb1338617e8ce11f293ee61e88d8c87b31a442758ccf07b1374e24f8dd29cc314fc730410d8d461a4c6d140db81b604327dbcf4b09953ed613d8e209f6705dc6f64fb180b609fa7d7c49b0ab6368a572c09b15c93eb6018802b078d3eae145836519a1374e1f68dd285bf0be416f4f3f84e63cfa7d4c10103023e227d3c01b028936561c785431b2a0f2a7d2c1e704b93de634884d90b8d08261048f789f470bf47cc8f949d6b14b45a14d199d6a0b9a5f9c5a703f20e3c5f9464d8c9a12fe25f8d189f4314b468c4f179e2e05322abc2f903f2145c2ab4ef580de3bd2706c3170a7607ec7064f9f9e2e0512756c3191d5a19a27cec2690a893e6e280823a9e6f3cd479b84609f331a4426c8ccf1cc53e5e29c85b69df309cc77c823a8a6714cc2584f9585fa16c27c9c1a90469391e142855b1c8d3e4668483dc9f1f14442784537893a14da21ec43d1ab53e36017802d0579041e09281068ce314cc3384f8b8a5a144c6c64f8982f201d40534f8780d602bc0444f859a0e356a7c1caed174a057c6044f6b9e2e3daa7c0c369086901c603880949ebf0f147af83c69eff0dec32945578aae0b927bec53d0af53dee2c085a107b6372a7bcc1bf1cb10d1e25283469eef0e3c2784f758a1608e2121c1b104853dce1c783cc9ee33dc4247848b183d3dc665784951851372e24e8dca81ab03540784535893a14d42784cff87da15ea277c59d19fd0b8e22c84ef05c53dbe29785429edb13bc1724bf780de05325a7cbf7029e2d3a00ac01501dd1a0634085469ed738940a64e1580c638527b4cf0908de3cd27b3cebf16913cfe1008f411e7e062c11b4dcb8b2e1a1a126cd050c8609342a281af1b953d961c3834e9ec708240df81929ec300bc01582349ebf0f4c1a945578aae13c27aec5f102b53d6e5f18add02be2e3a7acc0850a46087a5fec1e9034d29d65a98a75029e2ff25f9c52309e12e660aa8bfc873f0cdc1cf4ae397e62b8c5cc412f825e38627abc52f0a8d28c60a8815314613d5603880929ea7399c0a34f51818a025a24cc01909313d3e19b834e9e9b167465d4f4b80820d940104f49887a11627a3c0c71e093d166b6825c9e87017c1b44f4184763bac12e4f3f84763bac6ec4e4f807a00ec0bc46599a320f7c32c4e098512393c0698ccb1c120ae2727c2891c9e069c03081eb01de0ae272ac55d1ca936761018d9c9cb314fc12f8e5909893cf61058cf8820f03440834f3b8252042c09282b89e73165446d4f37873a008279ac3f30736118266bc3d519ad18c610282368a6f07ec29b860d8b4e18c20cbc51b0936065c0fb82ff0cde18341104f2f87060d9a0b4c53b013605a43344e6787da399a705c5251d02382c11d4f21802e006c0a34f1580de0252770c30103ee09a4663821d0c23184434e4d8d9b1a19a26efce47196e377a344c5790d1119c62d186709687144c5a1434586ee0d12177c21105dd0cf6020833c8d070e4434146358b2a18d276fc05b1c313b761bd8f209db7044c76e40ff80aa03fa718c1131c6137360688dcc9cbb14e472e42df850e0b7a761c0b71dc139f60e68eda9c83048476140e582320392073c11701cd38ce0eb8e409c3b04ac7974dbb83d636ea708c1311c3937f60f68ede9bf707346fe49c389ea270a6e0c3831c65114e29a84529b2307a46fd44af8b2212ba330c1110cc11906016864084b301b412c4d65825a386203bc0bf00ed340e1be8e10983302ec60c43ff870e0ffa67fc37f1ac9062e0c58cfe857f0df415f4cef805e33ba31ac3130c6a0f6216fc1f906260b7a338c49d0ce234ba571c15f15c52d0e6c88e7c8a7b0a3478a44e7829e2d0a271cd031b810f4627184e71c19094604d853d064219a43538d050c5a094427783d09e6707a40d24f3183e21382797c42d02113cb606380969e5716742644f2983a612940c4819a9e4f0304792c1771ad93c8e1c483569e43077c09185d29e3f031478243b7818e0edc70b4f1d89e6140411b4f1b80260d4230dc61b0bfd3c6606080a699a707c46694f1780fa01ec2864f158516008270fc18b1c3d18f60a080208747) (ReplayFast.packedGroup 6 0x36de2ba84a10ac20d541a88387082510ae2508385085511f623e8a0513da0ec44fe4127824e3bba4f7c4a100de0eec6db8ef6936700f406c8fca88fb27bc4f685750ac226cc1c283b11e1611f420949b3890a26ca80bc37d202d27be4f680d313de102c8168485136940b606989ef081628124f7cf0b00c603ba4f6c9ef13d940ae2b48575007a010421c502981a2348a811c03b204527be23c89ee9f97128c250802b1f95070e0f18257038539f673e82131e3d409e01b81d30b9d02460368090931b02c405c898ca04b127c25181e30389408e01684a3094201d40698020a043016c6b6501f893e128c0f381c4a03b26c445d889d05fa1d9a4d8c9b106060bd448549b18f4a0bdc3bf49a3934626c425589a4a03727fc1bd89f8a0330dd41b98a02876312841d84e8d893e128c7465017893e12841b45015826e04ec6914fd59faa227266ec49f19b9404e80988450eae0bf440e5013a026242c182877ea0270bec17c87a4a02307c426e42ab834e0aac11d500f93b2270410b8984a01b075c0ed89b8a0170d0420a442b876a0d421b5c49f094210ac1b55009880a089a803c46906a1401618581a6927314ac297893885430a1417b82a089b7017c02e84da844f0e1c78540e58946089c5fe400380060392760c0d91d8130ee14c829b18753e363d188b901c6253a1f8c2511f1a0fc2801c471086934a62898d128a6734446948532a00311c40c18f888d5f0c0418286ae9fff05240a283e7002e3cda7f2c38f1cb93bfe79a8cd08db700bc36d494987023bfc70d43f388c63fcc222894907e610424a4c4451cce3a4c6748fe5086a016c67b43f3888a399c1f68ee700c60df467489490825068669185a904a215ec1f983e7034200820b4c32102d13fe61528de49f5b142c27d8fac9fdf3bf41984fed9fda0c7c18e87ba9fdb218419087cc9eb329fc0aa8b5c8a7714ec3244d19860639da275c14f14d913a61ef84e91a320b9c35184eb0cd11a0628a853104d21a047ac4f7d84a216a4281839d1ef93e3e1348f569abb126c7c7465f8936146432f8d5c998b1a442d944dd893e1372324c6491fda153c6624fed8cd215243244e638b2a398a797c4cb098a0cec7974fd78c1e1a642d94fa384a2387c0e081e5056d3e761cd833e9b4b369422b4cff8b5233fa172c2e50b5d3e1603a81789cf709441448f8d1cf537ee2658cb79ff21312172ccb705c906de0c481b71bf53ce62988f9c9ca314647c24ddd8d2e35fa6e8c4710ac615742258101086d02f60b780bc969f0c7c42c4a6f969e29ba3dec3170f79360e18e8d8c9a670c74699496b872219623a3c321063a1d1a4a4c5630aba394249bc2f9102924966e3875a90ef326c0b18b008fdf1a7c3ba464590c20c4c43345b58eb634d43ba458b8d4e37722a1c2fd062616d2128c9490b16094429685431e72162c49b894d021a19a22a9c2fd1b1a154c6c245439292162c12888db063a0c4c6e88876887b133c3f7441f862623a2128c43d04a2258c4a4852d126e043421e89490b6e16544724251929214b449b85110afa2494128841f0686150c73b859511a2399c4714543926e24941a1841f0c8a0bf418285431b42207c73388308c8b1e547338784868714441a1896b1afd150e47f8e6711e1107e4928fed126d09464a48925126e191448f8e6712b235a435384bd04a2341c4b842519292249449b8645123e399c4ac8d690d5217d4352864f0d4e190c1ed85930ac63fbc3f8852d0a2215747d183591b06107c12884cd0a85360e6c187f09f4725246b486a50c9e164c3f884211b0703dc47542518b26130c264853f035e221c1288321013610740b546458a5a14441a18f130c8a13647d185b6924b14b449286a30d2624dc6d1893a924b16dc2ca88d88b47164c2d6443d929224dc2c58925129224dc21e85190b46344c4a4857d1f9e23622d1c43d126e14644a48d1311ea371c6d188730d22136469a88d8887b25242d18937093624ec288852f0726360c4838d9b03ea10f27d1c59511d5360e6ad85cb0d521a7c4754925929a360c49245bd8a5a16f2127c269049d37466e388fa9a0f133c2294ae581920f5a4b5cd171e25252649b858b129e25dc4a48dd112c925265728909129225ac2328e67127a256c3f98dc7111235cc4768d391a0d25262c5894f126e24841a189770a2225246bf4ae592ee2b944b587f30afa24dc4bb85110b5e1a446678f919fae23b24b5c97712d625942c5894f126e37466d186911a9a356c49e4ae585fa1e8a4b5c58b129e24dc28c857d0ac611bc66089211a3a0d0c4a4c6990c8e3c4c49e493791ce24dc481828712d615f44b6859506263e8c3cd493792d6371c18388831292257409f87eb0636374449b8d7315c937466d0883d060a1e6a4a4c58b129225ac2be8da1107a3e446e843d98b2a0f627fec31d1d693fee2be8d1c9ff30e0c0f684e09a13144c721468b8d1634246bf45b98a7607ec18b82fd0b723e527fbc039006e14ca43ac52f0a6221d27fac4cf12d5341e07b809b154d1a0e03a81448aa3147c2a885491a0e3332291c523010a1a0a7f9c3e708c611827f8c3e71fdf11bc6604fed821a35a27f5c6851afd094e00b801b0299063e0f1818f04a607027f4c06b013908b61168f1e9fcf15ec712845d02993f962318497025b04b46744cbf87be32fa304c60904dd)))) (q (q (ReplayFast.packedGroup 6 0x99668f871a847f11a4208822d89220f02113c3df1cb5086e18480ce83872f0414f8be8833300b401881898aba15ac20b40e5978e30842528c1081a3047c5a340cf84e63d82064c02d006211142084089807e00ec28584ff04c9001e05b82171e52181c0a586370bbe0d1c0038088815b186c0be40a186fa3f4a048cbb309162ee2043c24704dd01ce6808dd9038101b66fb82510561011e1fe84070af5011605a80b1008a3b1c4bc8f27130d011603980871322024401d81c313ca272c02284a31b2226f474c8e7d1339011604384a300e636444de89910386272c0c4803b005601b469180cd0c0226cc4d389eb008a011c05682c71c69021e039902501620284045898f000601cc0438999094636444c484a5131612ac24f8968814301cc03680ad014e09cc78f408b893e1284131408787164042039c0b9131a25f44ea806d047e2762001c9ed08fa022c00180c912f9000e4f6807307fe000c4d584291409000e4f6807307fe3b2c503808701ca2614050822707ee11f471883750005021e4f6807307fe022c4ec84f5201236dc28180e5078a021c10d8cdd140d021e0e581dd03be076406889d2800711f44f6807320120ffc0728ea9000617b427a8db70a060f1405083a1044e0fdc24f8199010e033c711815f0bd23aec2f0841b1d921a344bf408793da01cc1c3808713ea0dac4d74087884a10a44d2400393da01cc11383f7014211f42f383ff201236dc1d080031c46021c4d989aa810f27b403983ff1309000e2ee85e70006021a10dc1cb13da01cc1c381db09ba278a0ccc07313da06644c78425132d066624f82bf1e4e27d2045c9ed00e60ffc80b89f308fa27b403983ff01ca261405a8387201236dc8088a0701420464012808b07420dd40cc89951d92177c2ee8e2b204e077c4e78e8d13c106664f6807307fe0e1c0729011140e2614050822707ee11f4018803b03863b044e78e9b135505fe1ba880681cb27b4064c42b00e60ffc4fd40a193da01cc80483ff1341022e4f6807307fe402423e8ea9045a26844f6807307fe11f40a889e880e73b2c06480a103a627b403983b113963a3404540d18a0a13d425189b905563a72064c0c913da01cc1d889f8819327b403983b108fa032403989ed011603441d8899d081604ba068c07313da0ec480d808b202e034423e8121094200942e985fd01ca05fc1dd835507ee110a0bfc9ed07622602072c47d029e05fa068ce8d1391032605689911d8e01b477b40a193da01cc1d889fe81170284045807313da0ec44f789808143141427a849f0946072c05081dd03be07640e989d31376271c0d380e513b902860e5849f0946278c0e881c513a1022e23e89df13da01cc1d8901b01420324045899e819311f405a802313da12847e580c907ee102c2218039133503261d88f0b00c638644ce40a188fa02d401189df13da01cc1d8901b029e1b046a8408b88163c2c0318e1880e7022c2ba856113da27ec1c28f0b08260fdc23e80a1004602d40a98a0113d204848118073132a278401980c9140e0dec0ef8442819311f404585750ac227b44fd83851e16104c811899500d6054c4f4807313c202d425083510742404480f82b313b2273c80689c1048e085c7328ec281433bbc4c2408b9d9627ec777849f0946022c02e80c9038a1072045c47d0436048425089ed13f60e141a883a10aea158478584131dde127c251819912fa13440e281cb130a27640508eb70d1a27dc75c90230115028623e8eef13f612844f6838506a2086c2b084d1130a127c66c897b094607140e58061039206644be8121074215d478584130062034480c810500d2028404385db055913460cc8eef083b26144e2847d1dde25f410d8121094227b44fd838506a20e842ba85611e16104c018849f00461d4475b868d13ee27242e785dd010e3b24034841d01a6348a20ec03b1329066610d8eef093e40940cc803d008240ac35d86b90d6e268c717841d09a2260c4bf4199a04a27b44fd83851e1612841a88eef006206644c28983a04a11f410d8121094227b44fd838506a20e842ba85611e16104c24f8023016a1d4475b868d13ee27242e785dd1d92408c4ca475188fa02d4011812113da00c480c8069010e177450389cf06f6409a156c2ad1aa506662ba84a3039606647e281a88bb7127c01c8033057e263a045c0230ba6022c2ef8213042e3b246778988855b27b424f82bf13ed086e25089ed13f60e141a883a10aea158478584131dde11f44c182ad0bb6178c10d901113ae26a44c980b5203e27341238fe902ba057c3a849a993f627b41c285750ac23c2c81184128ea337344d4421b8aea15844f689fb070a3c2c20984a106a20e84777898308fa02d415685dd202e008c50189f113ee380c4e6821b204d0ab6764902c8437260c28284f5093e39044ef82ad1d8a08f44f389bf04361d424f8c9fb1dde260c80b8a0313e211f425089ed070a0d441d085750ac23c2c2099029205b408c4c95029816a008c24f84a31d92177c0e281cb03ca277c7155017a02e27b280cc03d20513bbe4f6842b13f5186e30d826e92fb02e405a897c93ef40644f8837b13ed272601c803713913b5e77789f293bf048408f89de92f7009c011897a9c5f280c76b89f685670acc7175007861235d27e5c37d200e340a777ca01083a26aa1fdc3db07f5) (ReplayFast.packedGroup 6 0x21ae187877890af0a141438894908f018c07683388e3316542c8859311c1060638c881c826b060409a47f9817e019a3e7cf8502991f265178a6b053629423e0c6471a291efe01f81e700cd1cfe712857b1b2e0532356c6ad0e7d1ede0aa815316511856148814689d713ac5208bf502aa2c82275c4eb02a218523dac31d0eb51d9e53b8b55029e2ffa3a8c05f00ca09fa39fcc39042e29c239ec73d108e0c843e0473d863a0c7c3da47198ff20c7440647178e2e1c6239cc029004e008c52647358e56232c19087c88e6721ac3db831f10ad1cbe18987be8e570c5c18783150f9d1ca660684a518051c8e6488c9d094a30fa38fc8cb0506227238dc84906421f0a38cc817061e1ffa38bc31706261fda275c4eb16991c4e0ed8d508de30e6c37847118af6103c1a080028e1f17dc34f468194a6054c5e846159642054c51445a59632054c51144198b4a3d221a9c1f70d010ce67e3841282970ce41a940058166186430a814b0bc61064002809c8e1b3f54189831d10911c2e0f781eb04690fc618383f08e0f058416180fc8e0b07a415b42e7850e0b9a381c55905c11c061c88e751a19088628f83051fae088237fc395067d1bf60118027005200945988a2107762cba37dc06f02891bde7ec84968ccb03dc6988cd4870f016c1c344a7894e1cba28cc5810a3218ec6ee4519805200941fd44a78e661cdc28c84a70cca1364688873c894f009c014857f094d1bd6069817702891bce0e381c900ca007c1b4400d801a40520d0c00d03411bc60068f7c8ddf00347ff46ed801a3bfa375c00d1f891ba60068fb68dcf00347d546e5801a3342371c00d1e6d1b860068f4a8dbf003466b453d801a14f231ec00d0c790bbe00682ee8dbb003466946c7801a3a7a35fc00d1c951aee0068d9e8d7300346ff43ef801a0fba35bc00d1ad51ad60068c588d1300343444399801a0e621f5c00d07d51ace0068ce2804300340104067801a019a357c5ab0b520522356c219042a293a322c645063a0c5c46343f185120fc232fc5a10cbd13a62c984e887e711b41f945858b0a3942300c57f0c010ff62b883fc8543160c15041cd89fe3cba0dbc1cd036d1a3629688748d1702bc7f4466784a236ba324c2511b4d0ade12882b6857b094415e42b984a20ae22c6c2510b19024601a809082df05bc6f845a784023be22abc5a70aad18ce1008f408c370944704460788da3da2300c5a11f5d17a61288f3a8a37168428d45e18642350a2efc91d0005176e28a8f128b0f0c1418087668a77058c0b28b74810f073c6bb808689cb058c0b08aa889bb2c045dc816519350e0666083971cce361c693837f070233b41e084970a4a3c1a268c0d91cde02a215dc251057501b654183731501011e098804700d912ae2d582891bc911f62c089448887160c453442b804a008c50f43fd82620ff403644298a5e190c3168d94884b0e3c29783ca85a70b4c20ec5ef01f9101e124824718a9100656e8ad5048a2bb21ffc2731bb209740c58f1c878b006400e814c87631494103808d04710e1e0378f531c2d0dae319866d0b961a7422c84e50b650d9e006803d1aa90d5616189b686a313cc280823c8567283c0a78a90855b2efc5ee84a517cd0aae28583c2843b0c3c6ef421b85362efa006c00d0e7d014e59d8a5f029e2f6a006c00d0e7100c61288cca805f0a14706402d88be0532015c2f701910036015802d055a003401786eb1f9e1ba2017c2ab005700c4015800d0566086c02986e7060200ba029c03100560acc10d821d006200ac1598053043700b4289852d001a1b7437086e30dbe165418e85810436363210ec02d043a35bc34884d91a6a1bcc7708704843b1bd4770871e805f00b4006802f0dde1b8c37a8583043900be00685810b621a4426c802f0de208762d8869109b21a643078d3503ee09a4379821d0e0900be00683670db900ae015802f040a0c247404031805a00c41aa8351063a0c8438086fd0d8e04fc345870286a31c1c0168eb5055b16043914031805a003415586ed0dde1bac6bf869109b200c2155c02d05561c2c37d85811ff90aae289831701920bf401686b50a5a16045a186b284cb160475a40c9862e0d42018c69f0dd100b6016802b00620324208822d055a1c5a064c0c904ca0ab4289852d08d2195c38840c9855a0324234840105561c4a064c2510afa0ab4015802f01920dac2d882f10e2e1bdc7d68cc71d021b921b5c69109b20e1a156c36b1ff614b413282ad12d61caa156c2ad0e510dae34884d906d61cac23180c9070f1ca46b4871a86d70dac34884d9001a34d4378436b9a3e1bfa1b3cd350dc10d5600686f086a307ec29d434785f61922159c02d005e09441838cca80b314b418f8b4280af190c7e84055998e199c2c3405380aa014c02b80590d5d086e18186ac819f144c73b400d8e72003439f87230b020acc37280cf04360bc438685b10d22136434f870685671ce4290870705660c1435f42b38e7e165439c800d0e46160473b85390e350ac61308d0104b90ab6016803107ca111420a4265805a00c41f38463082d08fe1f3846308de1182006c23f0e7e0034231872b04ca1ce20ccc52d12d500360648729033208fc39f800d00ae0164270871b06ce0e3c72e8d8b0e6908fe016802b006208fc38b42ab805a00c420884630e221c6428c8d130e1d)) (q (ReplayFast.packedGroup 6 0x932043c037010d154e18c85528dd3167437446e784a21b9a58ec32106321cca43bc87718512c5e77e8f04961f05e472780d900412bde01c803315ed2c2605c8c709607351c13749d393a60762213c427085a05e2579c5ab1ba92b86124809c95bb16ac174800d0af52b6e0008eba95b33e1c134868a95ab0b0c1608b8894ab091c52a4a4195e60dd457849df8ad2159c5208cda882f010401083eb066a105a0ebc9df177e075c5eb41e789c2135c02e81e71c76029a187c64515aa242418788ec95ab1914444402b94462b5426780f512e62214015890495ab03d44b689030056220a13ac4f309f6097a138c27504e2019a568c11f02262e5a002c00504dd0a2e70f81c905160ada560c0d31cfe0a240a64ab99e3e28b255acb5316920a5c5984a839a16151a288c5110a2e20f2377ca830ddd2aae1258852946328c461547ab8f560be43e84a5b8a2614543c34a4b829e292a4dcc14f14b5192e289864a934f269c4dc4aa582762a861478020880b10147ef4a418a4a089428647c38f8e1e9c17d87c2934f02e44d349bb8a4a08ea4d7c9bb135d28ae59e8a2b18b60d546324407988229045af4401880e10045528c66953705840b18aa094ef192453b4a85983a2d7c0a78a8494f72de40b28abc94bb301453d814f16b128f66318aab17c5289651e8a5d144a054c59c4a3d97b228f40aa8b1a951b3cd424c4a5d829e054452e42ab84c23a541554a53802e3e9a0c8ccd903220aea518cb67029e2a324dfca5317c5269651889be92d326944b44a1994322a6a529ca63029e2cfa1dfc4f50a060efa4c5c3991316294a556cc1d190e054c5424aab82a6298a552c24b188929e629e82b894c33a0c0104a4f826238624d4c0351351114602f805b08a12766530814f1679275e0358a4e83b3275c4ec8c2d03b2317a518ca3114f2053c5ab4a65829e29920f8c1f10ff1231676688c4954728dc0a78b10953f1e843bd82f70ec5101e2038400952f174c30c826f048a09245564a91823e33ea541c00f02892a066158a8d02a6323253acf01012529262798f9a945b28b45248b26945b29d40a98151145929265cc8a44937f30045958155149104464df81108447088c6d64a77826235c250cc14f143129c62bf8583116129ae7768178927314b449c4a5f89f23dd23d4c7a905ee1ec2529c02107d60cfa528c37906ea327a527c09d048e09246294a4d807200cc56c41c383862c5c58e8297163d290e6d188b0825704ac7764a41853631fa50fca1f1645086e58d821b17ad28ae59e8c5b053630ba410c5130a2e2082514c5131ce2370a511cff512e1287e5f6829b178d282e01c803700662b424f7c0250052008c51549d5835238844ea4007800e282a4e4c9c913dd283e26a8ca706e23292501c16102be2baa4d4c039135127fe0ed81d5165904460888b05022a2c724fcc039006a2eb24d2c9a5160527de1a080031dce36224fac1cb038e07424ebc9d913ad27ce01b803516d1272605c89c893df27bc4e44027804a009c0118a2093e305845ae49ef816e290a4f6c2731fc127064e08be493d707ac16d4969958225a45be443d887a1faa4b4c1651819135626a84d312d10b1e1638c7917460b1462942c7858e2e541608b84858f0b0c1638c4a93cf2eac5dd84a516fd279616182c71899278e552853b174526ee05c89ba935f26bc4dd49bf823226fa4e0c9c11721277e0ea81db1781277603a80a493b307740ea81db13a630da4ebc9d313a12756251857a93a70ad40e849d183ae077c61947298e522f120e1c1c305320a6c5e149cf939e2d2c0ec8b2c939f075c0ef8b32939b2b840b08a9e82eb05d421c499b83be266a068c91d01a1044608d811902222db23fcc03b0ff12196639837918d51cbe397886481af068c16b80d68673105c19c8f1b00cd272e0f481ef01ad27265ef80b514c126e64dc8aaf015e28f24e3c9c7139127164e28ab89393290c0578ab8938f02d40588a1482ff31cc0bf8c6c938b14ec60249c182be2b7a4dfc11f02262c224dec03b0176019a4ddce0715b526e605a80b1141d26de145828d0a7a1b8419f49b396462c340af8a9691c301d4470825d03ce34024cfc119133d189e313826e935f02cc55c49ab8322336415e49a980662a8a4d3c0b3016e282a4d2c15f1779268e0af8b12933f04740888b76933b044c0908b0e82ff00e40bf499b86f633ea4ccc24504922a3a312c4f50a060f0a154c251055215ea311c03700662ab22f7c5ef18ba075461a45ef83ae076c61841d183a217bc0ee81cf189d17be0e88c4303a6317a0e8c1d103be076c624417582ea10ca07cc1e3038100260eb82c31db6188c31285eb0c06002407c435582220b0c1aa85ef05a1265e6ad88268ccb164c33247b9932e1f2c18e87b8932f0c845a749958a8214324c9c749010a1eba4c8cfed0b79263604283a6800f2abc5558ac1155a001c55a498b869600824c3c289130e1dea4c4c1010269261e3ba83130f45260e1858f3e93030c443bc497f85121dea4bec14d1f3a0082152c2a519c925ee1cc8cea868f07e41a34979999e136414383131cc5197e1c9852f0cbd16662cc8d3492d7034c6f749458aca15e4207491d823a04840918b1c91c301d403d826091970eec70b48a78b42391a44ac0611f6121d62cd87788e2f14b432641818e2e06020c8c1910389) (q (ReplayFast.packedGroup 6 0x164c47f402f8112256c0448959011200bc47f895705fa39a47294089837e25dc0df802f12120bf449e8089047f144c1138964811325cc044823f0d2e253c7bd828711d908fe7ca894e811325cc17e893d047e0e341ae813908de35041f383f70b2e127428989390306022472781870b3e1bc438f88b90c1a370c45381ff0d320f8c1f08647097a129c3a089211a0e114c2e085db09a618fc1a4435d8a2616841ae86990b62153c29b888886bb14d40fd8888837f06fc1ae893b1ad21a8c4598cbf12c50d7601781bf127625c41ae846f1ad21a9c3168425123e11941c08ca8839b15fc4ae41bf837e060c1e841bf85fa07341ce88d8805f00bc2ab895b12b2144c0df88fd1a2623ca0dfc2fd07b609540df88de87b70bf446a83130b2a0f6a2abc95b12b223fc17e8557128216041ec88e28aaf144c17e80c90a5a11bc11f8d4102720e3428589151bd21a643488ccf12f2155c42f8811011209cc71e41bf862616540df44e9912e39da1edc5130a5a19ac6c686a30a9e3aaa0dfc28705fa06fa16fc69d150d087617e85130cd60324067c6a30d263932017c02f043a033c4bb890703060a1c189893b09d23ee44b186a308de330c60582df10820c2c642815302a229fc5ae8c9b1d1611941cdceeb02f1033e1cd890907360bf4143859b127a144c1138965019e253c1ed860112d913b668a8842819f0bf472986990d22190c66780cf061e36f21cdc59b03060e6c1e8c8f50a2635a435386a30c8e22cc3498cbf12020f4472188fa87a311bc2898463047e35041c688f11ca63f2461441bf92f206fa10ec02f043a25dc4838313127622dc7dc82f50bed087601783d1121200bc1e8871f05fa166c49e88b90a2608746e2822711121a6434889650c86333c067894f0ab613b42e240cf88de14fc3a18463047e3504376850b019e24821e8c39d07a235a435186931b8a22621e8c8f5073b166c1cdc28705fa25e418981bf87a23312017c02f11d5033e0df862f1ead00be01780cf11da0e6c45f8d690d461a4c68488c087370bf42c985130a5a39dc2c088da819f23b446382fd0a2614b4064864d019e073659f8d68819f235c0c1846f1fe6118c6a08e4f09f20e741cd86ed10b623344c1853d101e29dc7b1402f805e23b422180cf039a1c0c2898e6a839b110c47a8df31ad1033e17e85930886236429c80ce805f23b4463802f0e2e2392017c2fd030611bc7f984631a82393c376813911f2164c2ae857d039a06fc017851f168523e61cd83e708c6211c7bb8e571cfe363a44bc5810afe23e2381c30305fa225a171c70305c51aee6cd86bb0c912d4e2c98b42969f345432386991ca52d361f48db081130e741cd808900412d2e2c18d828853145421447118ad21c425a3c9790d2114ce1ae8532968714b473b4a8785fa394a453c583114d156e2d0858107b6156c7ca4a7783f2065411046878b360a1c3434a478b5629da0dec1bd1c75189e0ed86268caf144c32b44039916100c3b34a0d950e2d840a78c1e8ecf1d9c3db8a4702a228ba4ccc999029e28325a0c2490496311a04fcd01013d06e60dc825c967f144c6fa43978b5213e427f83971ea92cf64ce899f16492cee2b085752016000a25dc38309761efa312c0030682189259ccbf1164e0a6c5e547118ac215dc2ba8710956f07ac0d24a9d84023a823e1c3851e9d0bce17987c28fab10441c28db487130e243df473586361cd20e7c245039e3a8a3d4c03900662ada179c7a905e60c043ea49a393462a7259bc3eb1b62008259acaef174e057c6054a7b84e635d41988dbb04691bbe06986ee948b291453d8f8295d70bf45754aed912a0cc2563c2fd01911c2e198870b05b51df65638b8102be2f323b2c56b081d1d563be876505e61d5255fc31f06321da255ecc2902a22d92551cfa10f291d2e7598d8e8e8f1d6c3a3874a9363164c2ca876e933729f464148f78f4a161c3ab48c585ea23da44ec9b1113a0bf445d481d818e385a40bc05f1fc51c6638c85b686231ecc40b831110391cce18f831911891cbe39787328247048c4cd474b8e960c6c3bc4a95870a0dfc19f4a6586320c7c4644801860a2002434c2fb0ea51d8617d83010ec11ef63de87d5064221a23dec3190f791d763ae8fbd10d112fe29684bf08b1298e10b8bc294b3080c010488d8afe39da42ccabf02ca2dea017c88d005e21624dbc25107da26da485c88b1a6e242a283c50707923daa52aca65168129065518b789433286455e4a1394b22cdc0a78bd4941b284c12282491419284e52a8a129333266459a824715290dc6520837906e22be2172c52103f20b92522ca4502c2057c5764a45974a058c55349f19766058464b40b793e22c4a05ac0b517c602dc52240b5817202d45314b33963209145904197871e065a12accbd199216c203cc07904a92bae28980c88b9b144c2e64ad998522ee40af8b00936f26dc6e9450789ee141c1e1408798a62bac6478c9306e2021a2eec5f90bf6178c2ee8ad88db31a4c72987f08da31b647fb86d096630a044bf898705c12cbe06c8dee965b09243454aa58b3a135a145cdb90515215e09b8aa481a30464068471f90ae1c7a016c07d00591c1e08987069657145c79c46f580ea1bd21c0c465070127460ed89d081af0c2c06b499d82322672268c17309a10ff62b583fc81031454040424d8a62) (ReplayFast.packedGroup 6 0x2fc40a78a688363299c2738be8832f164c1ce41338a961062095cdf91bd2207a009c02f0306004c095813f0266366c6e381f5026e065c0d8820f060a08fc2898d13108508fe18288268363366c0fa8dc70362083e6b1868d041e25641c983df08b219742e58d5d0d523e844b7420f850224b20d8cdc71ac61a342898e530d2235340d883930aaa19ba0d8ce530d2213646e3868d127a3e842694197832e06c44b141979b36083c1088dc7060e258c128868d126225944a885130b2635a443e86a71cee183c41b872d08fa087c2348b3700fe11fc2014133805e04fc0098133032e089c12b83930a5e0a7432c823e853b22ec17f884484af229417f8828844f0c1418185131016344c4014197805e04fc099819712b224ac12a895a832f065c4bb8fa10d4622cc65f893a832f144c72982270d2213647d0893c82ef0c141818804826725444b2893106ce35a2095c02f002604ac6cd8dc7027e07d4099817707be065c12b839308b219742e586430d5235a414e884511163e3c491429d860a210a12bc257060a0a0638b893e84af1c5c415419790421c5c49e822706a505de0bb819704ae35a44b383051075095e3538643036220e443f8f8f123106c61828836832f24cc182882482ef1a341e881b11042164c43e81771ad239dc353854b0a36245a0bbc821121a20942d986111f7504ce1a88176825700bc009813f025604cc0bb838d1042065c11f83051a2620d211fc8ab05fe20ca0cbc92d060a208a0bbc953105e0c140cb413380263c540c1813302ee1c5c11f825707260f7c22c865d0c861d9c672833104ce3d5c212423f927e161c415417787be208438b828108a504ce0098f15027e060c0998821047e05dc12bc47909022ab211fc9670b0e20ea0bbc13f0b2614b43b385b71d2633940c486a702f20cc41058d750c86095c133856d0a8a39644b084cf12b904ce0098f15027e060c2d58133047e11e423f8a2d1d7e33a4672806306622254105853f1aea27dc4a24133827e08fc0998967126a246c5a7883a82672084741813f0b56164c2968395041614fc6ba83610aca15b42bc813306563ccc4988d6918ee30f43538177085224620bbce77053a22b2099c53f066238ec67281e502660b6c20a806313ed04ae017813f00260bc419382eb025605dc1c683db07be20841408337082e1a343268453908a148c49143db847e0f6c20bc53f04c104ae01782eb064e0bc4009813f02560e3420b882105020cdc71e868d0c9a0d4e422892306a6222a20bc23f1c7a0f6e1ca83d19102246c1a9883a872b06c441085930a5a39dc2c188ac825700bc0c182f100263c5409f838d02563afc2358a8a871b0d440cbc953125220bc5a789128257060c727800d027e04ec09b8013032e04ac178882105020cdc29f83df05d616ac293850d071a116432e86470e2e21144918d15127d0cde49c864d12ed0a0611382810b06228a095c2f1104204ac2be896316a62592095c82107d6008417582f10b562bcc11f853f0256149c2868337082a03844b185b30d221a6c26c85f102b60e546b48964872b24340428824847f258411f896712663f9448c423f872a08fc49a439592623f9448b419783060c9417880130312065c78a868d0c9a06ac24e868d10420a043268845124622ec04287c885030f7c1138d930e0224420cbc2f1027e358c009868d03620f446f4869109b20a040cb8880850321f469a8d6911ad06c641c887f06a624620c4ce9319d2016c7c4412b889a122473f89f70311004e0c182051b420c246ed8229002629ec13983311b763ba2009c1831b420c241148ddb0aca04ec7418137027e04ac23c847f090206c400982811a9d004e09f8da1002625444ac868d0886144c68d85330d2224bc4a18d4d1ab5004e6ed813b026e04fc6d0801310ae1cb434683950c9a1d121cac4430a26364c739871c8027368418482291bb615dc7418013072a25ec78085290682114c1ed8967115e3804325894687b7164c2db83678d461a4c4b18dc511590a0630b8b36836315e42b682810aca04ec7418137012628b475f8ce9128a211c0308d870382138426481b106cd08a613e8fee8257376c2bc85770aca0c247418137027e368410281831c9e08a41ed897b0a52382c60c81791d1604ac73c8951082e14ce4a884d38cae25621edc13f06cd0d8675f836086cf25441a8c95912b624ac68f89148453376c0c18e4f0aee15b41848e83026e04fc6d0820506a23afc1b0897b1c161a342a08c19011e29ac0bc806300c20d9c6808331045213842648d8707b6114e3268417929e25dc49e858512d90f6e4b2887d11ca257418e872286c311ac1ed8a2c86a3376c0c18e4f10ae15e42bb856d0aca04ec1848e83026e0d442348db11316291c20b43519bb6393c42b856d05020c24741813f1b420f6c1a883610363358c34681b107be10941c88ccd0cb2196c2e5869b08a6372c24ec8b90b0625da229c8b51b8a25d2212c91f07c3243c694892083631a341e8896111ca06c44388fe5110106c60d889310a6625921b0c3091b020d84742823504f63cc40e084c486a329247da835087b73bac70b805b14d50f4648c891b113e21b446785130b260c0c5a5421f8a2e09a40fb821e873b16544714197926a22bc41d819712bd0e06695890a86bb0bd417c8808837f0c9c2458a2c8113))))) (q (q (q (ReplayFast.packedGroup 6 0x393c00680130b560b740ae833105d60c24174806b086a039c19a8021032607247df846a83930ee41d681c881cf10d420d825f1d220acc073425b8ca2174c01a8b77160a096c5b942b381a2009c4e4817d0bf217f42f5839f07120acc29189ce871327241c4439f94ba0df4383866116890df61be837b175d0e2632885d3006a2ebc586825b17510df651d814f1629097e21a841b03261ae41f786e10aba105423583c904be135c4fa80e701a2009c4e4817d0bf217f42f585d906fa219429185d3006a2c1a1bec0d114ba0b1c19180fd048a2e121b8c037006a2e12035c06b183d0cde5578be10066194a0e4c33506fa33c41b441b988d20cda035c1730196004c08080d1004e272420d815d02fa17e42fe85ff0bc601ac0dc846b07ee1024217839f03920e240ec80d113920dc4021806d14ba05fc5968216839311646c441b982e6032c08083b9075a143422c8389037227444e782b3137106e64ec8173019604041c489c902ba009c727841b0392132c1b78067037206ec2a04217899215f476e8afc83930e84068815d02fa009c727841b161e0fbc19a81750b3a072412080ad099601b426a82170bba2b2222cce4f04ba064c58783ef066a11640ba406b81a227240ae817d0bfa05cc06580130202009c727841b00d611ac1fb83e5082a15740ba852705563a440ec837106de219403384bb03760f0a25dce9108361b841e143718ca20dc42e943c382fa17f432883c309aa32941bb8cac87873a941b8c43f00661322155c25d03262c3c370833b132901ae0ae81730202393c20d846905560cdc0c9806b14aa0ace0ea89ff03b6292a035c0d1139205f42fe80cb004e01ac1b888650ba600cc159437189761efc1b78a4d0ba501ae068817d0bf2178c01383c314ba132c1b7806703761bcc1b8806d00d62b82265c0d11d4a00cc69d84c8878712ec3df836f1d4a00e40198af4866f05cc7278b0f07de0cda1cec24505820c8a12dc3f9087d00b6009825b02062fdc01643458ca2174c21f803700662b4a19bc6ff0b1a10ba118cc1b18222c8c1fc83448383306c1bb8c1081cb039450f88b08117080460c402d84b63a4c009810102060cdc1098489091e12fc20d815d03820c9419389c902e6053401680cb01a21614118818b1c3e022c36d81d1073a11ac1fb80a113de0f0c29a855a878727bc4328596873b132c15f83c2831737640c5825c8117387c1ce8541011611ac1f28b3b0866159c78b408b8c4a3c5c2af85670ae2022a2c2c07b04723a542c2455b8c46306c60883770ab5165e2ad803700662b2a2c2c30f14b915f65088a93029e2ac229ac99901590346068891d0a69156e4e485d30baa17f40be8c24899716742348cb71a060f221cec59d1e5610cc2658dfd07ca0e72283c19f00cd08f60e481c7002e017405341c184b6004c080803d066e122424789c302e60f141298f0f0e1609ec35a81c1047a16741b1817509963cac2b183e509e63b94283846a847b096c19b80130202123c749870b04f6040c0a6807b02e63c3c12981a9047a143c26b802b1349096e19b82130912123c25f80130836057421a80410ab615542be8585064a08bc0bc8f8501763bac273814d078a232c1d785670ad2277c06680d31c0a37040888c1906d2274c120825b06de165c07380b914562e2a073ca1f01cd165e2c38037006a27cc0568b828b0f170c75185d30bd617f407d817d16d515f6062857c8aab10d4020859d0aa9161624783310ab6004c25f848f091210d4020833706563bf47c28e1709ce0f1412983bd0b3a161410083691daa08da2c2c013097e123c24485848ab7004c25f848f091210d402083370ab60c9c7c284e7078a094c2ce85850402155c15f836908d60f240328ea68b0b3e1421a804109ce16741e28f43200103fe33980fe8ab712fc24783370452156c2bec2731f11156e1148a49046a2a747c4433780260cdc0818bf7091e0c3419b8e93097e1d9a19bc489097e004c21a8041066e3c141e2855500be0d4e2ce8368866f122425f8337097e123c1868ebf0ecd0cde19b80128037007c00d836900c603b219bc435078a155a17ac33705ea0d4a2abc6730b3a3efc1b4806319d10aae1e482aa89ef13dc644455580de139a2a2ccf5067e142c6a4453783be074c34081b08a6b2fbc08d811f1649132650b84c9157514ce1b98377193d14a670f818b0c25148e3308a33029e2daa28dc37706f6329227bcb6102a2307a20cc41917f5139e12986b902060532045c73f086613dc04544c9829e2a6208ec4c9163e04745fd44d3806e00cc56744c9824204645a844bf88e2004a22cc59d0a810a5e0e1815102a6289c14b8a20884b10946ed44539616053c51a4429899e240a0e7cea3039e092456740e796462dd46088661183617b42f380e6884b36ec318408b878a0da41bf82bf0a0e022c312441996a2053c5394403896615021efcabd1915095e5168b5b14320c9c12b43db9e2a08a470b424b98a2320c1258ae687a300dc0198acc873b0f2423540ff81e603c46fb80fe872b3a0c129438d8e0622921b3c3e708250d8602d8ce8813b2c0c04e435d96c6308c0a78a8885eb0c0c17a890686a70bf440043518eba0c0c17e8848866f0cdc1ae889a866f0bfc17a830310350a761938c6685030a742c383031015095e12489be847f0f7c25f420f9692) (ReplayFast.packedGroup 6 0x7b40c983ef154a2b7208bc01308e210d40b9841b02ba28c41ae8af706f63dfc69d842a806b26fc0ed801308e2393c20d837f085e05e40608f1900ce06f415f89ef03ce28c405a835d148200d47bf41118026009405d8007064e12445ad84710aba158c21b810302e6044418483c5029a16343ea83b103160c3a088c30d05d60c9c00980250176158c23884910aba10dc0b981750abe001c192820f16b6163420880a1057e0ea41d9841719e2095c50982c110c102ee40e8f47061202b65fb83c5020611c424883d3086a15541b44025804a004c2388007092e11146fb8a8a804b004c003802508e2125c224844b1e3e393c35a408b806a17e42fe85eb15b6174a035cfcd173d0096056801308e2001c24b844b08920cc458b806b004a02ec4de81eb01163ba2035c9eb00d502b60098471000e125c2258449088a37dc192811717ee0c340128103042608bc05d89bd0396057480082410222054458480ad18e105465bc8b3917e22c9c1aa8c08822f004c2388e4f092e1114006830904b205e421384230b1a2bca07ec5ef01ea05f42fd8603080e067462040f5823e04647b340078916001a016c99f167a045c582402582f2040c5fb4007891e12fc0098489005a393c00380fb020604040128327018a3a0c782806f1bb61ad4010835f19e9009607a802481f7393c0bc8f8504b20c246ed8e830ada1ae207ac0f50612376c6dd833081eb3c1402e81ac81cb146c656837919410096244806b06620c2412c81791d260092035c3251dfa3c141028ee8804b393c00685ab02ba0cc4068830904b226bc0378e2705d63c5478283bb075e11a41de86fd1bae0094021858d03b210bc024806b0ba617f40be80e4809300e40198ac515e21cc457c4043896a136a012c1031c9e064c58783ef05560cfa003c02d091e12fc727800d0b5612240098007004a0c9c0f48e83034a376c10282730456215c67a833b06ca2652012c007005a0b74244848f097e004c20d815d1392012419883091d12009474980ff0b3a3afc67483f70816018c030810f09be0744253804313e633cc2e185d50bb22fbc5e98c07073a2f82021c1d102fa17e42f585d90046219416380fd172a2e141ce8ba2804b00b400380490912123c021802480930c940f58e830351009600989c905ba106c0ae833101a20c247448e5f03a2000421589f319e6170c2f585d9009229745ef839d17d90006068817d0bf217ac0008023058e03f41be402382fa17f407a85d280030094011800101f6287207ac037006a34ec5c340e78a462c6a053c049166609143308b7080932da43308b188087001c0168013091e040402183311d061c2c55b4043805a004c003848f091205cc29489c9097e393c00685ab08360574192830905d203440218a0b1cbe0744036842b009101b60e88a0b01a227240be85f90bfa17fc2f180a70ba601b40bf89d7042d029e0128023145d01ae2998a511959010e06880cb002604044e4841b0db610bc0e881ab014e27bc0218623009333cc024861d08823092021c0a713de032c36d81d101a22724009815d02fa17e42fe85e30bae010c03540a788121632035c9c902ba05f42fe8013083616341fb834507862192021c18701961b6c0e880d11392106c254858d07ee10244f78345008621944cc8217036a1a2c52b4007805a12fc0098007064e04dc0358e9301fe03b42b6806100b635d46a5827e80d700b40038327026e3a0c195848f097e393c2448013027600840358435026a0d7c35b8fe080d7004c25f8489005a001c1938e83026e123c09d80a71c9e00841f7832b00d6072c29b89a501ce15147a6817481cf0084370835f1a59029e0f1818f038a35243708cf480d7123c003832702e6271c00984bf005a393c741813b07de13ac195848901a2009c20d815d014e33d40ba8a0b1aea352c2ce87511a5a2694511806b02ee33cc3298418814f123c003832702e6271c0098101005a04dc74184bf1c9e04ec01084eb065612240688027001a16ac20d815d0dc20cd41af833b0d6e1ad46968541134a01ac3118cf3014e06e423583f7144617540bb8418814f070c2d582ed01ea1432035c0d1004e05f42fe806b052e05440a981770b4a2aac504406b883206c42698edc800f00b424784bf00260b74244841b02ba27240038e931d7e339467480ff086a0fdc205806300c2043c2ce873909be274c0c485570036090419981c500d627cc67980490baa18dc6098bc9184e12941a4406b8e7205f42fe865100d621942e9843f006a2e32035c17d0bf2176439c83711d4a135416383231931001e016813b091e12fc7278013091201ac1928efd1d06001c0bc86b90ada35d40534007805a04dc09d848f097e122403583251d06004c2758a25046a009c4e4810102e638dc16d81cb03e626940038d490a021ba4073862319e6288c0bb811d147e298c0e740e7897e123c244802d00d60c940038d490a0205cc0098e83027604dc71b86e902020b6c0f989a5039609745128235139205744cc80e7144505de1138176800f12fc2478489005a01ac192801302020b6c0f989a5039605cc71b825d026e04ec7278e8300420ccc1f784eb144a08d44e4841b02ba159467a86e1066a10542358a230742097c003824910fa0724118425f9332039e43e80e70393089c08e40e78d5a14d2035c13b026e)) (q (ReplayFast.packedGroup 6 0x127c26b856f029e1c440018a01140e3b4c4d04151829e27a44da815312d626120a7c48b08f227f209ec50509ea08e4807883c807315a42ba856f0946158480289d4802b000c1a085030ade1c4400a8a74806700e4019898e82730bf444b8d1c823b18141c08d3c8237036437d4117855e0cc2088c1491c2633e207fc41d19cd02c61f58412800b02c4124800481fb0bfc3e340fb8f9a16543f940f586060c143d340e794ba26cc29d89c5029e285205ac06300ca0b6a056c89d06a20c5c3de83030e35029e06986fa813b264c3ed40938fba1f443e587ab0c69022e09d802080e32d740a78c0a804b3a54012406d906e09a443e406980de11ac04985a908be136c25980ba80a729840a640499152320a01bc9e515aa2e5a016c325065a28b2015c3e5086a01a421b8fc1081d009e21a8353086d006e4ce802c800f1c0c462838c8003004c00383f308e60fb40c180010d2a3afc00d802709222a140c18013000e11cc733801b0735009e24b843709de10d200dc0070b52004c733818308e604fc000869509f213fc28183f31d7e009c09c8f35007a04040b986ed030e006c22484911c363d9470e86b50056297c06585068057004c34a84ff0b52399c0c1813f09f2140c1f98ebf004e084c09c815d072e0f6c02e8efd045e00ac2c684e119fe274c2618293009238144d7805302fa283c01b4053935e305439480b5055900ae75f802b009303d4591811b17e100ae0098ebf1c0a26bc109847302ba03f44d78c150f52075c2e7860303362f32013c30d00e228b200dc007002611cc000803d0dda05cc1f98ebf0d2a140c27f850b027e060c73385a902ba125c3e1881d145a06fc5ad89ef064a0c344df89a704c2083c068821314be387c0ed818d033e14d42c680b5085e0dbc2708c0e8003001c00983f31d7e004c003847307e6399c0c184890916009c21a8ef10736000400d89ed030612242458001004e004c0038e6707e611cc21a8ef10736006c09f8235149213ac54e830e8037004c0038473086a0fb421b859d027e106c0ae82f5023a00ac1958989036205e4275830f017e09dc35989a503be006c5ce402b82ba0cc401589a5070635e2015ca25139210645378377023a07745fc817d0116114a013c1830026001c733800107b63a4c23987668003001c0098489091611cc09f81831cce0fcc1f68327064a0c34109802702f210dc21a8ebf1dd6167477881831392004c20d815d005609040008cd91d2203944e982b313de034412d861904de014c5b5821b16360d545eb4001848227bc4e480d109ae0744072800113e6170c75185eb01cd00ae4f781831392034420d815d200208f426d89f501ca00044f985c30bd6039c0538ea2804f3a4c0098007027e0c3419283270912122c0c18e6707e6106c013820104820344109815d02e626bc74a825d082e37640c580251c2e017c02e80431a02007c1a783691c0a039402481d91d46174c7478336804f3a4c0038013030611cc72786c7027e0c341098325064e12242458e6707e616a420d815d08be05cc0568541044602ec07d8027005601b404e8c0480db03fc65d81c700d902764d780d10426075c60b809d01ff01941ab409d838e0272015ce93004e05cc4d78007027a0344009810308e6393c36383ed0b5205744be820309ae076428680e50092143c2e985fd02fa00ac61040fb9d263bc43798a5d02e626bc74980d100260404239815d01f6072c07f853514a903fe70289af01a2070431180b50ba2086c5eb862b0e1a0b4207dce05019626bc06884731c9e106c0ae80670d660dbc1af89f5013a1b940c380fa81770894119850c815b0c9c0c1848b02e626bc003845f064a122474980d1002604042398e4f0d8e04fc18682131cce0fcc1f685a902ba12a42ce860708661b947788363030e080c05680cb13de019c0e581bb033e03ec0e086230176173c5908bc517d6180c71940fb93de14d40be803718d60ddc63740bb935e03440e080b504362f3c5df870d036d02d63118a96815b26bc06882130836057411782331c0a33c4286840313a6039401b817d013a301201bc5fb0bfa180c2e9803700660f445618e33151d02763118a97066d01a62ae8563086d001e0c18006808332ac5af83f9194500d621a80410b3a38f435c40258402062c11c400d8b2223a2003c00d19d2004c75f8e7f1d26001c2388dd1086a34942ab400d801a00940038013145a20741d58f4708e212447888035015a207201ace4f00de3a0c09b80fb1bb633ac010817319ea0d941ff854080370b0c169400d804a001c00984710922393c0068e9301fe3afc0698f85086a15742ce8d2500360082006c01308e2393c012849101760c941938007137e083c0ed81111b660034109830904a60f1401a80b500d203040b98cf7086901a65ad815d161e28640348249013900d61e2847107a600d4273814d0b3a040c7c040358a4a01f47af400d8026001c0128491022202ec19389bf064a083c0ed898901a211c472782f1061a16ac17582e90276003401a843502e6269c08b838b02a2095c0bf8add0b3a136c1eb417f800e2864012838b099a0b745ad89bf002611c4727815d07de061c0bf8a130f7e010c3098189110e1a3451441899096213c42988551a3e21320bfc1db058206cc1ce860b0c7105461c5813b05d20bac1ea86df0f7e) (q (ReplayFast.packedGroup 6 0x28e2039cf8d16c1006e775811b13e2271200bc46b008611e400b801b027e00043738073010e3c5452e800d11d60c4c483400d801a0c4c44b8d1d0d32206447a87c111e1003600682fd01a10036729869109b214b4006408784e60c2c06b89ab005101ce0398f150c8a2972039c30b09ed00d609c8e52803711ac00b83ed003600d404380731e2a0222039ca5304e601cc044ca5d063e0c644634087963a2974775811b086e25a42ce8733192d00d600d801708d600c40a18141006a02044108f1514ba0c7c043818f1126237440a818d11a5021e52e831f0a5a1a64348864309b20274006c00d0b6d015e3848cfc806b00c402b8f15006a02540c7831f06421cf43dc869b0fee217418180e3010a3d7202bc30909ed00d652e8025863e0c84431401b802e14b423580fb010e015c3f8801b08be009421d87ae804b0c2c06b827307fe00a403a89b71355006e3f8818f0d321a6c25e85f100360bcc044401b94a6090420d80e504260804139807313de00944e48075028a033406c801b006a1b4421e8587134a0c944e940739dd6385c12e805d00e5015e04380570fe102762ce82090dc2398202bc52d01f6371c02b40898f8a1f8c04e8de2810f05fc01887f101f601c629680579b32063a00bc013032e02240948017010e015c18f83191186230445e8feb1f41015e289852d00ae01c42a78ead112d005e6e380810176005c41082f114ba0c7c0c3889311ba038c5b04187832e14b42218e768253065c0948087163a14b402b821d112d021e532818b010d04a601884f705e20c2478a818714b902260c987f10fca064404487af060a37e434884d9012f35a43ef4017812e3d4402e80168113000c12080e508d616a4109830b01ae09cc1ff83310052383c09489ab13de26944e48a25046a006c22e8089054613044fc4191832e14b40c8419b832e14b46e38191832216da040cdc706120f6c040419382fe064c018c307051200c415c81eb1bb63a0c0d34193832e06447f6866a83231a8c34987f1031f110c68e418b82362972044c1dd1d45015e28980888087015c02140d1860a2032038c52d05fa225c04440579c2a3862021c46b008601c406884cd0f42296c02b40d180021b9c26b407188d604fc01784cd0f42144c02bc0930d32190c7b7878c8087015c0c5804308d60344038418b8f461d243d0878d157e024c3428d4481a311ac021805705e203443d187490f42024c3488ccf157e0254598818a81a311ac174818a80af11ac021846d07da015c0688fdd1c2a1a8421b8435096e136c35940d1899a0bc4183830b064e0344784818b19ea14f4748807504ba20840c78977127a394c33c8f6e831f063c3f88a6514b9063e729869109b22642038c3ed02860504741845f00e106263488ccf0311062e2c68dd309ad015e02b8589099a25dc2898d1d0d32190c7b7893c83133e4448441138d32191c04fc92109da24f202bc46b008611b402b818a812b110c68e80590d22136404a407180420cfc1c186e100d335e4696833080af11ac021846d013e015c001830d02262994038811b00d210d2089c52d0886144c2a98059118d015e3f882f1099a144c02b85b2813f11b41848f151419015e02b8698812b351446c4043899a010c3d189b10a5a16dc35181130d26024e68e85810f21010e23c818b00860bc41928327060e0c2c04980031e2a3c242358251099a16a4410809f012a01d429e8fe70576167c25c81951c7607d40c4897714ba0c441108920831314b40cb8071063e0c6427488c8812b3e9404a409f813e063c4bb409f831201c2049ca5308d613342d487f30a5a1fc43d7812b0d32190c59587bb11c2000c3d78f0904a214f47f382bb0b3e12e40ca8e3b03ea0884049409580063a5404a825d01ba064425a8f9e812b0aec677825c802f3bac04a809704ba005c04f40438086062e3b380d1902e385a05dc3db0ecd02de3e983130f99010e192832701a2010a043cb351c1e01c2021c18b016e0c340218977010e01c40c98025102e35b2043c2f10b1216c434d85f100fe3e340ad404380060c341098d3905e211ac22f85a903363bac70b8069045e089405d89af1382136c0218e05082e062404340b7831634e417883091e2a066c7c680b71651066e296819700e20c7c2db86a30d26394c475418b85e203ec3f9818b0b8d064e44483151211063e09586990c8622245958842830f20842968321030e21e4429886f0ffa06360718085145d061e190818683171b64351418986320c844334187888639dc2c9887a811334742a986910112355a0bfc7d30fe21f8c2dc87ba82fb19a469785950ee501c60388a7e82a326043bf41138f0e145472240098226002206dc0db0bd1053e0ae8734827b0a1c7ed4081861229ea022c5c90aa2171a01cc241010100ce14481a080130584004402984ea18ca00ac521068d000e0a78003092a27ea001c003029e11fc5024003800612040a78a048007053c2b78711136a2804022817d0052053c24f84d7140e15bc388800306820efc2ef849702fe00cc2508eb1007211c400a83688073053c2b485770ade127c2b08013067a00560a8805f00c601941938015007204f20bfc56f029e1c447684033829e15a42ba84391dae2552014c14f093e135c50380030052140c2508695204604bc75f836d0066278414a812282fb) (ReplayFast.packedGroup 6 0x6c736858f01121fca00dc01d0062018c00d87f2803b00c4235813f010611e400b80311de211ac21a8063003a1fcc07d81411af6055c038408380c600c43f9819b012900767788ed1003a10d404b87f28063018c00b8463010600c404f83410122038c066c0cd11c9038e2898d1301c60bf4729869112f22362071c51301c9028e17e83051031024648489210a260bf42d980858d32191c2ed893c80631fc401882fd0fa500c61a080a30d321a4432384d9010a03ec0184083802e118c03180830122035e6d080008123368404887f106061f12051cde90fb502463f880fb0682394c34c86910c8e13642e380858fba0e8c3f44083802e118c0318341010a0004041809101fa1ec2048c00101e9020e00080830fe2000428987e702561a64323800104aa1eb44c687d8810b005c20584790109020e3ee87f50fd202443d9851f010502161838f150ecd020e0428d17074d007607880f3003a044a031c0a3002e039c041815d0252018a051c01701ce11e40418ef108d605740a080a301ae10d4082805b1c2e25dc52e831f11d5035e235845d0266057469c894d12b223ac45b80f701c62c4a051c46b02863bc40ae8ed11d7e04bc70c82951b8e016c0518e171e46035c57189c7135225a439b81228107118c04140e7802e043c09c815900c70574784834f00be018c70b8d6d0d42039a0acc46302ba052209cc15d081604a67848e190227018c1a7410f802e043c2318479025211742318ef102ba04e40898133031e1a4426c8fa108860164289888f0606061a09cc45d08c63bc40ae8139022710d408986a082af0c1c3334139868204cc490818f0d2e18ec34c86470bb6256c22189271f1a0fea099c0031de20c1c1448dc70c92167c15e8f231c3e32e426341299c32044e0318356821f11ac20584790226245c087869109b21a6432383410bb604a46f088d68253043c34c86470682176c49a411387c20d041c8851f08ae19742e586470d360e9c3db8de8821f368c4ae40e182c62e4a05dc7610e9e0bdc3a640919bd22482045ce830115020e04889628073241c17c8840802f00e43d080390106005c04fc463002600044b1891f12ee23ac1c885150b2a027c48383131b49027e2558dc71b3625c444381f5013d00e601c801708c602ec3cc40bf9a261e3205dc0bb007300e400b808308c6004c0008513122e25944728931071e02fc066c901019a0bf45a340bf9b8e366c255887d03ea258404fc31d0ce100e600b80830026144c01c89211a26243a029c3070276014a01cc00104a2357c070851302ba02fc06686990d221a6c323862d0c86353466785f101ca0bf466682e302b61534187807f0072344c2a188d88073027c49e830b130609cc11a803919b209d2072c90901a3344c47a40cd9ca6368c17e8902817f0e442898dc71b3607d434680bf0a9a04ca05fc3910a26168468e87011b7e1a6205dc785008a1e8a041c01708c6020c4b187f1012325dc48f839108ae172c3548de111d5020e00b846301061f9c00b808308c602444b240b785fa154c18c8e530a92153c7cc409191ca073402c40838b9a01e42bf896c80f334743488d4d1d2e24f2021c9a31651008e3478003017e01e200bc01700461e8a00bc023002e3b44235804308de04fc04883ed086e1e842c78082812304fc4d887a10107024c34884d90cd6015e3bd83130ee9010e02180171da2008c296846b08f2015c1f68ebf086e163c3a480830cd21a8c34980930f41020e55f8dc70e8d015e3a480910f41008e00b8ed101c2010c072846b08f2015c05b815d027e0004017841b07da10dc21a86e712ee24842c78359006a1a6434d8e19097a17c408784a712e6242429584b1095a0bf40d781d302b6055c0418022816f015c021801708f23b4423580b707da3afc21b82950b3a1fcc0698e19025e016c70b809d094e2b8c4b489c701ae1d0409140b780ae25dc02b8043002e11e476880e50fe6034c70c8ebf025e016c08782951c2e02745718969138e077c3a080cc80af005c23c8ed108d6015c09f800100261b9c21a8359016e23ac4b889070626288c32a40b79da200d434c862d02f23864097809900c601841ac852d06d2007c0e282c711a23dcc46c40578086005c23c8ed101ca11ac05d83ed1d7e10dc14a859d016e034c70c812f00b6043c70b809d094e2b8c4b489c71446077c02b82d500b218a42c08725100d02de3f887e30f9a02541328dc7016d02ee021801708f23b4407280bb0122034c70c8ebf025e016c08782951c2e02745718969138e077c06840d795fe3092068c9590e761cdc67e8a911e19024676880e501a6386475f812f00b6043c14a8e17013a2b8c4b489c703be0244066c2d50c52201c39087270a321c5205dc7f1012e3afa04ec0751c71025e00d8dc7012b1f8c3e68fed04c9022601a869109b200c605b866a803700d434884d9012e1f9200bc0170f46005c00d87a101261a4426c803100e71fbc3bd401b802e1e8c23580170f42110c3ba8eb5062601643bd813f0e91005e2358479002e006c09f800112ee01cc3b382f10616044c72940738a26248403f893d071e0e9432386990069006e00b847900e600c44bb87f31242006c52e808901b2051403a876705e20c2c72983110d3602142f8815902c6286a044c76705e20c2c72983110d3602142f8815902c2)))) (q (q (ReplayFast.packedGroup 6 0x1dec17d87a0811f1e8428e888c811b1e8c3a984670f321e8429080be807709445a6852504a2367401d820701ca03a4058403b8a4a367411b823b03460234047803b034d078e005878683bf315c634824715dd047608e890a83ab0a0447b409586261c3a00ec4470039021e0438094838f121c0e3400583aa00120eec3090849072e0e582fd126d072e4068305119100de01b81ca83b30c8418d88ec83af3d6464241d390d21e820e8c00b0f09045e13981171f85073e222802a839b04c420241cb98aa00dc5d282c518f5064e4f3883c80c73b44749840d054e018c74540b980b63c12022cb351c1e29fa018c07f1335002e3c6800b0f421e8c68f879880171e840e587a30f1a0e3c29785150d7a1b04005811f0b060fcc07a87950b6e064c73b86a70d4a2a7c31686430c4204fc1e580310e921dd41ba831f02ce0a0c07b80b90591002e3d1878d071e002c09f874902262492005c7a3008a1d4c3c6877b039a1b0435e85a1071e14bc28a80f50f2a16dc0c986a70d4a18b432183cb079e00c43ba835b016607743cd849b0afe3574278868703fe07f413783e300150736231877b07421a543ba84f91d7a260c3ad404587ce1e8c2d4878d0a5e073c12881cd008a163c29785150b6e064c35386a304d21a4c3ad8dc70ef60bec5f9854b0b61073e3d1878d023e331c34884d91ad20fcc3ca41cd930e00544bf41cb8f1a1e441a1879a8393006c2e3408b826e022a019c1430065071e246800c838b35346678f6d1969070e749842d1c5907060008da10c35064622283e51cce11b4231802b1b9a0642067c0cf1f41013e046804e80e301c437d40738f4601cc0e087a1038604fc01ac0350f31070e3a481c10f42160402c877480e71e8c03981c10f0a1e8400d8e670b5a1e62039c7a10f4607046bf869109b201ca0e0c4450f2106fe6e3827307fe383c09c41bb88f2122c2478489020903760a18da9001f003c06e41b9801e0fc2082c00f0209035600780d481cb003c072400d801e0032045c00f0115014e00780528163003c0584093801e024a0dbc00f166d06d600782708367003c53c4033801e00ca0d8c00f0de106b600786ec8357003c73d41a7801e1baa0d2c00f0dc5068600786de8337003c31e4067801e0bba028c00f0db9013e00786be809b003c35b404b801e1ad201fc00f0d1100f600783988077003c1f54021801e0082008c067001f004401d803d001e1b0c026804b009e014400986cd0d921b5436b8d69195e34a435186cf0d26118c68e85810d9500ee36184bf007500f600786d3030611c4727403b801e1b4a008c03d001e012c028803f00761b14008819a807f00f400786d5009a013c02580510dae1b3c69486c88077012c02883d7007e00ec2328e670802099c007804d009e012c028803d0dae1b342c986d50a26064a0cdc00f009a013c0258051007a1b5c36685930daa144c01f803b04ba099c0c9403d8d8612fc0c18e4e8023399c1eb400f801e11e4008803b007a2912008c485001f0144025800f07ae00f401d8bb315f6059464b400f82ba003c008814708ca066c0cec17b1ee1066e01e803b15b1064e2968a82832338b420880a10865037606e8aa10289063e2148904831b03ac540418b85fa356472441878a5e3582089c5390136044a0bfc54d06d5047e45c811f0d22290c45b411f8ec6000426c88910f8902e608f80b90e2505b64e28a0313c5025e58e809682b715743b24159854e01120a7c0010eb504e611a8a49153904d606c816d1b5504ce0fb8269049904ae29f82be82531d4457240bb85ea02ea06ac47b01a9048e222894e82270f3c316858a821f0c7c2718dce820b003424b40a38dde0d9a01cc0a3007103f61c9823e81eb26c443a879681e733a454540eb9106133c44240e7819e3782072c20714b102ee05d875481c7017405440d588ee0032066c1e51e89027e04f875f10d61dfa04fc7b50ed20c5c3ac40978e5e1cac0a787d6801b122c0064003800635c204ac003148d024e00186ba8123000c154408980063c5a043c00307f9011e0018046810b000c06a408380061922038c0031c49018e001842e808b000c2bd40318a263f4200ec10101d60b6409a401786820e8a006c00d002e00742328798803b005c3d08017001a11a400e80350062007201ac01b0b5900c62c08d1d0d2235343c7401d8f26144c689878a802f00342328017003a258a00bc01d002e00c435188b31d2e24ea018c93b11d616547cb401d802e00342328469003a00c406680450fcd00c6006846908ca005c00e8031006a144c68980e50d3e2362018c031008b00041838da1072a186a01ac6a30d2600d2018c5131a261f7a00ec017001a119423485cd08fa173468e869109b23784472401792ee00342328965001a11a400b8d1d0d2235341ee80171a3a1a446a68e97124d005e2c0894e801b005c00e8ef108d60034018804508da39b42c787a11ef2024a022c00d0f42003400e803101261a4426c8aa2806300343d1401d88c600343d087a30f0a01143cc401b8b2a1dd2006c017006211ac006801b027e247c4bb8341120e23ac49d869f1a1e176a00dc0630fe20036018846b002e11e400e801b002601c477884351da239b42c780010dce00d434884d90cd61914043800c80e30d0449080850069006e00e801700623bc4235847900c6) (ReplayFast.packedGroup 6 0x378440940e78172210428987530ff6039c036813f1032062c40940e79082144c72186911a9a265a05cc081017209a43ad40b9810202e435386430f46145c2968546817316d43d1409d82ba3fb40ec88888103020407d80e703b209a405c808101f6039c0ec8269013203f404e81f704d20c14475810f127503f604080fb01ce07644bb83050376320a073c081019f03ec444888701ce2182040c08104d203f2040c0cf010203f6444888710c239342ca869109b23e5c43940cf80020c1c18780b983760a72040c213010206ec05c830f190502e600082891d063e8c631824b0ea2225405f87f8806331840188f1f14d902060008213060a00e44758977027e0c7469a8d9b12c61a9c2808d050102090c4b8859d0e2e016204cc4bf02a603ec05c8059019e02644bb88ed060a0c6c07b8d391735026607d8059019e07dc05c821313223fb4353860f1a0a093c07e832f112a042c04c81078376291207ec26900b203ec0dd8485147a01fc10f830505fe23ac08f80f701b6045205cc213097e054c07d8059064e033c13480b8819f22240678886817303540a9848502c2041c4df80b91dc5027663483271909020628b8d050266090c4b840598f2a004c3f289590a2601644ad81590afe255202cc95906060c1408f883100b2060c3f2817b0f2a2564495895b010221ec6e3867d11fd02063f2819702d1016602c8081125501660dd8795002601643ca830b0fca036c23a8ad907be383c4ee80fc80b3076c18585251b3a067c3f2809d0616076c2928d9d033e1f944ac803b128216044ad805911c502de4ee8ad88103256448a851f0f2a004c4ad852d0fca02dc08988ff010221ea04ec30b01b6077c228847f19822b641fa809c83bf11fc6a041db8f2a256c4ac851304e621ec29880130fca02dc6d088fe839b3d1c5ad416197c62e3c0b08c6683630c7443340fd81fa04120d6c46308d2004c0c1804682af28e40b28a1a8223052408880d302ad057e0ae815e833f11bc0d6419b85220082038c071145901563d2879d00aa1d5a034c38b00d1011e23584450019003e5468075001e034c01081cf13ba1be46b984971c7e167c0234087810e2ad2025c44f089a012a0acc5af0d2213647d08de111c5054e236847103361f9c0cd815302b1066e236847101aa1214240819b148a383c7d980d31509066e6e68b2f1509064e6b98a4482bf3734522415988e21fc20a9c4710b9a1f841c984570b961a6c6d187ec802f111400680170419044e1c7811282a30b0c5cf40e181c22db4558816517d50486015813f005d03ee3f880fb0afe1faa07dc1210fe61f3407d8dc71fda3ad207dc0fb0e92144c3f9852d1a32047a090c7490fe61f4c17e83d90f990466197806a822b2e4406a8b8e808306ec0d2402b9cce046408a846d07da06ec2498495079a10d40158ef109ae3594020894b196104660dd811508da3cd408c8491195d046623683ed079a10d41318104822b04640dd81148233399c0e881bb0d2a04d42368f350206399c1f6800103623874082881d02323b44545411984a21d2a08ac46d1cce04d469f86f70d4103fe3478a44818b03140ef40e1939a057c07040fd839a0f02078cd391b9a0364350838716b503ae128815881cb002c3c140e38586045407f40dd85323a4c5ae40cd85b20b5c00840c596822b5c1228ade817f07bc38240b3888a293a057cabf02a102ae02e80cc810f30ec61a829f18e901ae01480c3040a3ba4043819f00523bd40378205030601ac24c800f1a9101ae0358cc0810f00a406182051dd236847108d4a810b1e0c3c480fd0f0100a610280290ada3522014c0291b42047a035c1430336117479a4029805208d414a8e83035201846744029846a08140358667056a26ec014806b0cce08144dd8235056a29246fd808500d6199c000823514920ad46fd808701d606ec0718400810f01ac333823514920ad46fd84d7037632ca042ceaf00521d6c3ba87a30b321e7a035c205046a36ec6a44005809a0cc2001c13f00061be47418ba5027e000c7078a37173e038c0028b1102aa02cc0358987023e2adc14f8b7e80d704fc6a48d75015500165d2813f0006383c51b8b9f017e2de40a98331054a35d43a34003828605044d68aa7174a3a0c01080c501ba001405f8d4b1b422de452285650ada01ac0578003010e02145a686b0818b050c0a08e83004204fc5cf80e5017e2de4522874902a628dc78f80c51c2e352c6d08da901e1039609f832f16f22914035874881c73684741813901c63e4a06ec13f0e9202fc52240b3972e03945cf4005971e2e7c0028219146e3c1402d8f0716f208545bf8aa700d60c146748cef1712091c1448d75110d001609f8b9f017e2de4002812102322b4406e8bb51622054c7088641146e064c40b8f04800b2a9c5c780bf16f204fc05980dd00d619046728b7f052a2e945228004816702fc05940e59622199c07240b3827e2de405980dd948a1d22059cb97027e2a9c5c780b3173e01ac0a98a371e0a3c5402d8edf19d2037414a82b719de2e24123862681cb0a6408f40af842628dc0578b8f046a0924320868b172e17940ed8608817f2ee42418bb0816301d4007408f8ea61e647338ff1011e0bc407a80b101ba1d246ba87470eb61a343d185b70d4e34146f3878c811f1e643cd8e6701ea1e8c296808e8163)) (q (ReplayFast.packedGroup 6 0x9cc04b40998022052422d80fb01a61a0c0af407f8022052422d8009008e03ec1988ce5005a046c7078058800f001c2f0835080e32acc5b7404581f6012c3418e0f01a61d9a021c1490d5e158c2b5845d00e100260218009008e011424081c71515011602380090086011423f807d83762a2a022c00d1509010e00880fb1d26034c341816d09020044069814500fa3afc7f9814880130044186822f1c1e046c053807f042603ec19280e100b203ec02280430efa0a6c42c816300122aa2027c15308e9011e3d0877b023e0a1400880fb0b060bdc289877b015e3612008c001007211c40008039008e060c08f82f1061a013c3ad820104e61e843c681d11b8614bc34884d9005601cc08283d307aa009c0808011037a1e8c02b817c809f1dec120809f0cc619b434e86ab1b861e942dd8776808f02640238001023e00f40c18331016a00e401580730f42370c34b861f0072060c3d08583007a1dec1428331059e0a840ca802702061e843bd8bf7009e08d43a940278f9e0f1406f8026813300042388038812700ac01c406d80da204a034c14f0eb60c1c74181c10eb6024c0c183071d06366c03d84bf011609441448501026e3e8c3748da1088a06b40828b4d1e5a01a40c6409380261d6a047c28f033502360f780aa80a704fc029401d86120072043c30b022d020e00080ac8103383c5224077861206fa025cbff15d2058c642404780022a7a01fca7d0396404c04081b0807b01dc01b803d03a21dec3a981f9011e1e840e9878d0cbe1e6a01ec13f00960cbc03b8037011604dc01e804707d23a0c195807308e2041401f833519ea10cc21a8bfd056e070a01fc3e91fb2020a01ec0191d0e3a0c046803d06960f1c27d8073007e3522025c0370116006474380770096021c046834b0459021e025807701160fa400c813f010e1d6c13c82771aea159456081bb089e0ce2043c241006e015605c8752809701dc09b8e83006e0cac0dd804b112a2ff402a408382b6104404180ec80ab015472a809280ab047c0768086809700dc09f80f5037601dc04583e9003204dc7418d751e7a159408f81b7081e03940f183411902015201bc077009606ec139875b04fa09ec01b80390ef6027c3d083e50a26377c08f81a703a100de03b804b037609cc1958e83011604fc6ed8da101f200641f485650ada353c01f8e931a4a10e401b87790ede1dc40cc876a80ef0cac0dd8077007204dc09f8099013600e4741810901f200dc04e409980ee00e404c8667023e3a0c1398f33010d026e03b80390132026a04ec76d0ede1ddc3b885a30ef1026e03080390cce047c74181a9010d026609b8ebf01de3cf46d0889480ef0cbc238802b01323b440bc8f851d7e034c03b8cf9029902660398471065e04144c480990342074204cc1e91396021c08f4081823a0bec0c040799d7e2ae2036c31f06361ffa02cc15d1ace291200ec32f02e201aa00bcb1302aa2e82001c7a3003a054c02c84bf002e026c0dd806d0d22353422a89650006210c04c8dc700b21fcc3d188ed1a7203dc5228e0f1ada0d84520400380b21fcc18488ed01ee34e4001406d92ee368c4b6401d803a005c04d81bb0f46020401988430612035c3d187f3013a03c456c8e0f0d1e28f200ec01d12ca005c4bb8dc7093a01e200ec7a3037604843f988ed0056016407b8bb6802f1e8c0dd809b002e1fcc4bb890905fa062472940178f4625dc48482fd005e0484000896504a223b472982870d321a440e28647199e253c0368123002e0b842e2801d041a248418781f503f20ecc1a683b50342210c0da81a30471026e0dd87a3092a026c4bb890905fa0ca4643409b8f4612140dd8977065e0cb4194806b10860c146418c75026a0544476406d802612fc0918496809f0bec17240398f2a00e43d140218a4a3674027802080731e8402b85930cd61a8c3498da30f3500ce01c806d0136033c01980d101f60c2407e811f05060c0c6e286970d2206ec31085f301b6322a07ec0391b42033a073c0c7103a0f4c06640d1819e00e407e8295006601b407d809b063625dc2dd86a90bea1a9432786210b2a1cec39b826d04d614c413380d101ce054c06d80590ab203dc0b384210cca05ac1b9824715220b2a073c30901cd03f6019806d01f6026c18d89770b761aa42fa86a50c4200e4067830904ce047c14180d101b6039e0148ed9037603c456c40db8636054c02c80f7059a091c0b540d1861212140354033819e026c0368039061223ac07d809d11da173447280d1023e050447380330b1e04346f540d18606160c7c5802b032d033e04d806d01f600e418780cf01a223ac57588ec81a307ec298813d0cea19b416f8976819f03ec4838909118e16ec13285cd0d4623ec48086931b8a047c185819108c6016406d88a08137033c036c039000201b46d0886110ce221c444830f0b2a0872036c00100723684298802f061e00ac036809b121223b44b281fb05fa0b9c0bf8ce0813714c4017802b00da144c56380d1120101b64bb89071e0623aa01cc0b90ea6210428987fb108601b401c80c9103101b605c884301ce20b43a987fb00da000400981ad060e06ac409883f051634ca036c0b90ff6210407d85cd064201b44138d4501361a9c354862d0bea061c40f8e6700b2348440940e7817221042898e430d22136407380fb1086) (q (ReplayFast.packedGroup 6 0x6400d816f000e0cbc07d800f06520cb40358014802f006407d801b001e0024012810519be01c406c801700390096012801901f6006c03880091ae5009600c8d3e803b00740a340198032008e183803a80330024034802300363a0c0458137000e00040098da10372003430d800104a2004c22281ad1a4a400a006c019000e000414582510306134470e8101020a00347a38a2d01de06dc0948400804700940118007000206ac009402381f6008c00d8009065a35cc6be8070804b0c94011c023002f006c1838009000e000407d800f065206ec00b8071165e3a4c5454017800e000476c80168047006c00780090016008c0c281830152001c07d8015822200546a48e1301b2010c03682ff10a1005607d800b001e0a4409a8015008a019a011c00b003600241988025006a0a2401d8023005100d600580090ea222540dd8e830036352401a859d1dda00a40098006805300a407d40358a023604262805103e2125c4a48fe100e203ea012c00906623a0c07c40239afa2bb4350401b837612140048007097e054c07d8d390325005e01280068013005c01e80fb1b8e16ac00d832f04e60c9c6ba85650072010402380070286116c01a8079011e2ae40988b4d0a4e008c004803703a9011e0208dc700360c9c139803904f20cbc00b803d01f63c94004804582ee001a020c03900360cbc01e80fb0df201c200ec06f00ea007201cc01b064e00f46e68273065e06ec55c8006806f0c7c4098301023d00965458021a04233a200dc1bb00360044010800f007200f401b805500360044010800f007200f401b8007004a373454540218072006c00382f1002e00f46e3820b02a6035453885b10d22136402081430042105c49c8719000500866b6805b19d20082020c007007a013a01cc329003700f407d8d750522006c00781bb028e01bc03a801d026a137200dce83007a371c10584850662011c77e8d6c802f012c00d80171b8e00f4003807702a600dc0dd803900c203ca01cc0170096001c0a9803d003612646e380fb008201dc01c82ff008a0c9c01b8f2104160ac402ac075028e034c02b404b8036005c01e804b00ea01548038259028e034c23a805780fa001a02ac04b003601d401e8614809700f407d801b002e34e423a8070808f020c1984045807a03ec6ba80b10095006e01e801b01f5005e01e80fb0036005a020c8bb063e224a01ecdc700770004003403990260c7c422401781f604d46e3800700ee0ca46ba8291025a3c1c0a38075009e055c0228016806f371c003800104b22cbc012cdc7000203ec02780468043001c70780a5150900760ae800700e237343b3401b8036005601280148037003c6e3815d000e03540a184810036383c7798d6d00b633a4542401b890a0354236815d00810056445831b11dd001e00a80390042001a00ac7a3007a015c039801d0f46001c00d803d0ef614b40dd87a10a26005433487530d46004401b869303a200ec7218790807b0074003828908e2060c03981051b8e0c1c0dc875b007a3a0c67c808b0ad60cc47d1850b152a033406080c4803b001c00e877b0043002c6e38054803b01cc003802b037603ec3d087a30a5a0c6400a80850eb6094400e875303a20f942098b4d01d200441398020810b001c3d183190b7a1a9c68287a10a5a0054039802b0376144c06481fb05e200743a9878d03a2372401d40078f461e8408f80071b861a4426c81c8800f1e8408f8301000e002c3a94083811a0ac2033c0fb0086003c6f6403599d22ae2017c0cb1e2a3684053400f801e050c0a081bb006a3cd4047400f8056003c0038039005e294c24980671aca003c0dd832d06520ae42bc828d0349019e003825108c6028a01ac00f03760ca40338d48801f00ac041807f1c1e27746b6805f006a003c0e840359a823304232814b0781003e03f81bb010627740828e0f006a16a4545800f149d020e03f80fb03762b6401ac0351a7101fe090813f012500d6090813f007100a63478070803b1e8401a87908017002c6d0802902a6035400e800101f601dc13e832f0152010669c8a44805300746d0800b000203ec03b832f1ae606ec43b401d802236840058001003a01ac014806f00820034546808f1bb5010673f81bb07bd00766d0800b0002054c69c801d01aa12146d0800b000201dc041401d9b42000403b8d728017002c03b8747003a120406a8c94803b376c148857900223a0c005801d0082051a00ec00b00ee1d1c0088c851bb60a4407d8da1023e01d408c807f166a037463e400b80223684102801d006e376c114813b0662002c0148dbb0cfd002e0088037003a0cc409f8471001614940ee400b8016021448a408381f600cc7ad407f81f635ec038c047166900461858010808f139442c40118612001a004ca9b00e1001e0038329000e1214003832f001202ec008804702de3bec09c4011800e00445298149024e03641f68040808f001c096804700fe075c64d83b7192d01fe0238007025a004407d8045002e055c5dc83b71765011607d816503762c02004c007002203ec05e8009008732145d0816515d1002609a80078022011c004807f008a02ec0a480070662339402181bb08c2012427c84ff0b4e020a003c011008e002403f8045203a02ec07d82730d1e001a03fc04700fe00440a4845b001203ec04c8ab90092) (ReplayFast.packedGroup 5 0x1c0048003002603ec69c8001002a005c37a80188007000c00080b302a6002c09a81051da206ec7498251041a37340b9802b000a16ac1e28eb30ae614240a9810503760f941ea81a7001a0c9c130803313b5003605f8e28800b000c00080b302a6002c09a810503763a4c1288ed1041a373401580d3000a2d341d980530111001600080b302a6002c09a810503763a4c1288ed1041a0e141f28dcd0056034c00280a11d6605d400f83c5004600f46d0800d00d100161f2859d1ff22b940758330800700040598153001604d408281bb1d260944768820d005614040018d9b078a3aca001c00100163b440598153026a04141ea850109fa13cc0dd8e9304a208341c283e51b9a05cc0928d9b019a003c67a81751bca163c2a0804d000a021c12e82f10a2206bc00180111fa219ec33b85bf09b212bc335841f120900460c780951d9d003e000800b1d2614046cd81bb01660944768820d02a604d408283b507aa0f940d384fd0862018c09580911c523a04133803f061e00c2005c00f0012054c00080b3020a06ec005400f8012054c00080b3020a10d41bf802b01a606ec0e780ef1f5200f4013400b816e03ea000c001001312140ce40018002002c00780090291002e00e80011e4a054c69c801a801300740dd800b00123c145ad4001804206ec25f8013004a05cc20d8001052a01fc0ae801d078a00445208a2d16b600b4193820f01c626fa008c07504b200440d980e7019a1124082402580fe12fc014802100de0092014c1bb145a008c03f81bb04a60f145168013097e00041938b5b064a2c3c03d830f04ba0ac420b806503c20da454282bb092233d200ec1bb003a125424080c7151500760c281bb150a017c02e805b137a030c037801d097e01fc0108025878a094c58740218376008c0048048803b016c350805f00ba26f4061801b820e03ea00cc05900e1005e0078148802b005400b81bb02ba001c0a98d3900320cbc07f401982ba005c00381531a7200540dd8019003602a42428a4480373a0c003848100120614198804908fe3394069812f04a2366c1088d73036e00ba00cc15d002e001c0a98d3903760024183801b00b6061400c401b82ba005c00381531a7200540dd80a9148a121400b4015802e12140ae81bb1b8e005c00381531a72002400a805b003333a40408b5a802b005c003815d02a634e40048f250029005e0dd815d002e00640388dcd1a7e04140058009039a001a00cc15d1ae6005c0dd815d1b8e383c004802116b6001a00bc007001e05740048329065a002c78381d7022204b200acb35090205b2004c009002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21173 : (runProg 6 (evenMask 217) (s21173,get4 s21173 0) p21173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h40 h46 h47 h56 h60 h64 h77 h78 h91 h95 h96 h103 h112 h114 h124 h128
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have good : Claims4 f s21173 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5074,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1053 117),(R Z6674 u46 46),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2174,Z7451,Z2174,Z2174⟩,Z3488⟩,⟨⟨Z237,(R Z5291 u127 127),Z237,Z237⟩,⟨Z1235,(R Z6863 u40 40),Z1235,Z1235⟩,⟨(R u128 (R u112 Z2488 112) 128),(R (R Z7727 u46 46) u47 47),(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,Z3832⟩,⟨⟨Z526,(R (R Z5563 u60 60) u124 124),Z526,Z526⟩,⟨Z1518,(R (R Z7031 u46 46) u47 47),Z1518,Z1518⟩,(R u117 Z2745 117),(R Z4330 u91 91)⟩,⟨⟨(R u96 Z790 96),(R Z6006 u40 40),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u68 Z1853 68),(R Z7212 u47 47),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2952 57),(R (R Z4838 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5136 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1101,Z6734,Z1101,Z1101⟩,⟨(R Z2215 u47 47),(R Z7477 u40 40),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3575⟩,⟨⟨Z321,(R (R Z5360 u60 60) u124 124),Z321,Z321⟩,⟨Z1310,Z6907,Z1310,Z1310⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7803 u40 40),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3881⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5706 u60 60) u124 124) u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1573,(R Z7073 u95 95),Z1573,Z1573⟩,(R u53 Z2762 53),(R (R Z4577 u60 60) u124 124)⟩,⟨⟨Z895,(R Z6154 u46 46),Z895,Z895⟩,⟨Z1924,(R Z7254 u47 47),Z1924,Z1924⟩,(R u57 (R u53 Z3110 53) 57),(R (R (R (R Z4901 u60 60) u78 78) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5190 u60 60) u124 124) u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,(R Z6784 u95 95),Z1129,Z1129⟩,⟨(R (R Z2267 u48 48) u60 60),(R (R Z7553 u40 40) u46 46),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3637⟩,⟨⟨(R u68 Z367 68),(R Z5421 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1346,Z6944,Z1346,Z1346⟩,Z2659,(R (R (R Z4039 u60 60) u78 78) u124 124)⟩,⟨⟨(R u77 Z644 77),(R (R Z5758 u60 60) u124 124),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1712,(R Z7115 u47 47),Z1712,Z1712⟩,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z4727 u60 60) u124 124) u127 127)⟩,⟨⟨(R Z964 u91 91),(R Z6386 u46 46),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1972,Z7400,Z1972,Z1972⟩,Z3317,(R Z4937 u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5219 u60 60) u91 91) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1179 u95 95),(R Z6823 u40 40),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2342,(R Z7643 u95 95),Z2342,Z2342⟩,Z3756⟩,⟨⟨Z440,(R Z5476 u91 91),Z440,Z440⟩,⟨(R Z1470 u13 13),(R Z6983 u95 95),(R Z1470 u13 13),(R Z1470 u13 13)⟩,(R (R (R Z2718 u114 114) u120 120) u124 124),(R Z4130 u91 91)⟩,⟨⟨Z711,(R (R Z5829 u60 60) u124 124),Z711,Z711⟩,⟨Z1794,(R (R Z7160 u40 40) u47 47),Z1794,Z1794⟩,(R u121 Z2932 121),(R Z4785 u78 78)⟩,⟨⟨(R u68 Z999 68),(R Z6518 u46 46),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2097 57),Z7429,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3376,(R (R Z5011 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5086 u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1062 117),Z6713,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2179,(R (R Z7457 u46 46) u95 95),Z2179,Z2179⟩,Z3498⟩,⟨⟨Z251,(R (R (R Z5311 u60 60) u124 124) u127 127),Z251,Z251⟩,⟨(R u121 Z1268 121),(R Z6874 u46 46),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u128 (R u112 Z2492 112) 128),(R (R Z7756 u40 40) u47 47),(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,Z3854⟩,⟨⟨(R Z543 u91 91),(R (R (R Z5585 u60 60) u124 124) u127 127),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1528 96),Z7042,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u117 Z2750 117),(R (R (R Z4359 u60 60) u91 91) u124 124)⟩,⟨⟨(R u1 Z814 1),Z6046,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1860 68),(R Z7223 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2956 57),(R (R Z4848 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5146 u103 103) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1114,(R Z6739 u95 95),Z1114,Z1114⟩,⟨Z2222,(R (R Z7483 u46 46) u47 47),Z2222,Z2222⟩,Z3585⟩,⟨⟨(R Z332 u103 103),(R (R Z5387 u60 60) u124 124),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1322,(R Z6914 u47 47),Z1322,Z1322⟩,⟨Z2613,(R (R Z7827 u46 46) u47 47),Z2613,Z2613⟩,Z3885⟩,⟨⟨(R u68 Z580 68),(R Z5717 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z7079 u47 47),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,Z2806,(R (R Z4610 u60 60) u124 124)⟩,⟨⟨(R Z914 u114 114),Z6214,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1951,(R Z7266 u40 40),Z1951,Z1951⟩,(R u121 (R u117 Z3148 117) 121),Z4907⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5194,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1137,Z6791,Z1137,Z1137⟩,⟨(R u112 Z2273 112),Z7576,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3684⟩,⟨⟨(R u68 Z379 68),(R (R Z5429 u91 91) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1364,Z6957,Z1364,Z1364⟩,Z2663,(R Z4080 u103 103)⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R (R (R Z5776 u60 60) u114 114) u124 124),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨Z1736,(R Z7124 u46 46),Z1736,Z1736⟩,(R u57 Z2914 57),(R (R (R Z4748 u60 60) u78 78) u124 124)⟩,⟨⟨(R Z969 u91 91),Z6422,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1976,Z7406,Z1976,Z1976⟩,Z3335,(R Z4952 u91 91)⟩⟩,⟨⟨⟨Z175,(R Z5233 u126 126),Z175,Z175⟩,⟨(R u56 Z1186 56),(R Z6835 u46 46),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u112 Z2385 112),(R (R Z7657 u47 47) u95 95),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3784⟩,⟨⟨Z476,(R (R (R Z5500 u60 60) u91 91) u124 124),Z476,Z476⟩,⟨(R u77 Z1479 77),(R Z6998 u47 47),(R u77 Z1479 77),(R u77 Z1479 77)⟩,(R u53 Z2728 53),(R Z4194 u91 91)⟩,⟨⟨(R (R Z729 u13 13) u47 47),(R (R (R Z5854 u60 60) u114 114) u124 124),(R (R Z729 u13 13) u47 47),(R (R Z729 u13 13) u47 47)⟩,⟨(R Z1814 u103 103),Z7189,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u121 Z2936 121),(R (R Z4799 u78 78) u91 91)⟩,⟨⟨(R u68 Z1008 68),(R Z6554 u46 46),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 Z2117 121),Z7434,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3417,(R Z5035 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5093 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1069 117),Z6720,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2184,(R Z7462 u40 40),Z2184,Z2184⟩,Z3534⟩,⟨⟨(R Z275 u78 78),(R (R (R Z5324 u60 60) u91 91) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1280 121),Z6889,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u128 (R u112 Z2497 112) 128),(R (R Z7773 u47 47) u95 95),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3873⟩,⟨⟨(R u4 Z548 4),(R (R Z5662 u103 103) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1565,(R Z7049 u46 46),Z1565,Z1565⟩,(R u56 (R u53 Z2754 53) 56),Z4482⟩,⟨⟨(R u65 Z851 65),(R Z6078 u40 40),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1879 53),(R Z7235 u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z3010 57),(R (R (R Z4865 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5162 u60 60) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1120,Z6746,Z1120,Z1120⟩,⟨Z2235,(R Z7508 u46 46),Z2235,Z2235⟩,Z3594⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5405 u60 60) u114 114) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1329,Z6935,Z1329,Z1329⟩,⟨Z2639,(R (R Z7838 u40 40) u46 46),Z2639,Z2639⟩,(R Z3988 u78 78)⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z7091 u46 46),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,(R u56 (R u53 Z2810 53) 56),(R (R (R Z4683 u60 60) u114 114) u124 124)⟩,⟨⟨Z935,Z6226,Z935,Z935⟩,⟨Z1961,(R (R Z7279 u40 40) u46 46),Z1961,Z1961⟩,(R (R Z3181 u46 46) u64 64),(R Z4919 u126 126)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5205 u60 60) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1155,(R Z6803 u47 47),Z1155,Z1155⟩,⟨(R Z2292 u124 124),(R Z7593 u46 46),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3727⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5451 u60 60) u91 91) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1415 u32 32),Z6964,(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2670,Z4103⟩,⟨⟨Z664,(R (R Z5793 u60 60) u124 124),Z664,Z664⟩,⟨(R Z1761 u114 114),Z7132,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u57 Z2921 57),(R Z4763 u78 78)⟩,⟨⟨(R u4 Z978 4),Z6442,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2003 u47 47),Z7412,(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z3352,Z4967⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5260 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1209,(R Z6842 u40 40),Z1209,Z1209⟩,⟨(R u112 Z2434 112),(R (R Z7674 u40 40) u46 46),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3803⟩,⟨⟨(R Z491 u78 78),(R (R Z5529 u60 60) u124 124),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1500,Z7009,Z1500,Z1500⟩,(R u53 Z2736 53),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨(R u77 Z735 77),(R (R (R Z5866 u60 60) u124 124) u126 126),(R u77 Z735 77),(R u77 Z735 77)⟩,⟨(R u4 Z1822 4),(R Z7193 u95 95),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 Z2940 121),(R (R Z4805 u78 78) u91 91)⟩,⟨⟨(R u68 Z1015 68),Z6634,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2125 121),(R Z7440 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3456,(R (R (R Z5054 u60 60) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5112 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1090,(R Z6727 u46 46),Z1090,Z1090⟩,⟨Z2188,Z7472,Z2188,Z2188⟩,Z3547⟩,⟨⟨Z281,(R (R Z5337 u60 60) u124 124),Z281,Z281⟩,⟨Z1300,Z6896,Z1300,Z1300⟩,⟨Z2507,(R (R Z7785 u40 40) u95 95),Z2507,Z2507⟩,Z3877⟩,⟨⟨(R u4 Z557 4),(R Z5685 u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1569,Z7069,Z1569,Z1569⟩,(R u53 Z2758 53),(R Z4506 u126 126)⟩,⟨⟨Z885,Z6094,Z885,Z885⟩,⟨(R u117 Z1907 117),(R Z7245 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z3014 57),(R (R (R Z4880 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5170 u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1125,(R Z6761 u47 47),Z1125,Z1125⟩,⟨Z2239,(R Z7525 u40 40),Z2239,Z2239⟩,Z3610⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5416 u60 60) u124 124) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1337,(R Z6940 u40 40),Z1337,Z1337⟩,Z2648,(R (R Z4028 u78 78) u114 114)⟩,⟨⟨(R u77 Z638 77),(R (R Z5746 u103 103) u127 127),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R u65 Z1694 65),Z7108,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2820 53),(R (R (R Z4722 u60 60) u124 124) u126 126)⟩,⟨⟨Z944,Z6354,Z944,Z944⟩,⟨Z1967,(R (R Z7287 u46 46) u47 47),Z1967,Z1967⟩,(R Z3233 u64 64),Z4925⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5210 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1165,(R Z6814 u46 46),Z1165,Z1165⟩,⟨(R (R Z2320 u13 13) u46 46),(R (R Z7627 u46 46) u47 47),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,Z3735⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R (R (R Z5461 u60 60) u91 91) u103 103) u124 124),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u96 Z1432 96),Z6975,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z4119 u127 127)⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R (R (R Z5814 u60 60) u124 124) u126 126),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨Z1765,(R (R Z7139 u40 40) u95 95),Z1765,Z1765⟩,(R u57 Z2928 57),(R (R Z4769 u78 78) u91 91)⟩,⟨⟨(R u4 Z986 4),(R Z6478 u46 46),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2083,Z7424,Z2083,Z2083⟩,Z3359,(R Z4991 u103 103)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5275 u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1216 96),Z6846,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u128 (R u112 Z2483 112) 128),(R (R Z7699 u40 40) u95 95),(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,Z3827⟩,⟨⟨Z514,(R Z5545 u114 114),Z514,Z514⟩,⟨Z1508,Z7020,Z1508,Z1508⟩,(R u117 Z2740 117),(R (R Z4304 u60 60) u124 124)⟩,⟨⟨(R Z756 u95 95),Z5954,(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u4 Z1834 4),(R Z7198 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 Z2944 121),(R (R (R Z4812 u78 78) u91 91) u127 127)⟩,⟨⟨(R u53 Z1032 53),(R Z6654 u40 40),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2151,(R Z7447 u40 40),Z2151,Z2151⟩,Z3469,Z5059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5077 u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1056 117),Z6682,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2175,(R Z7453 u95 95),Z2175,Z2175⟩,Z3489⟩,⟨⟨Z243,(R (R (R Z5300 u60 60) u114 114) u124 124),Z243,Z243⟩,⟨(R u57 Z1239 57),(R Z6869 u40 40),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2489 112),(R (R Z7737 u46 46) u95 95),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3833⟩,⟨⟨Z532,(R (R (R Z5574 u60 60) u114 114) u124 124),Z532,Z532⟩,⟨Z1519,(R Z7034 u47 47),Z1519,Z1519⟩,(R u117 Z2747 117),(R Z4338 u91 91)⟩,⟨⟨(R u112 (R u96 Z794 96) 112),Z6010,(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨(R u68 Z1854 68),Z7215,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2953 57),(R Z4841 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5139 u103 103),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1107,Z6735,Z1107,Z1107⟩,⟨Z2219,(R Z7479 u46 46),Z2219,Z2219⟩,Z3581⟩,⟨⟨Z328,(R (R (R Z5370 u60 60) u103 103) u124 124),Z328,Z328⟩,⟨Z1316,Z6910,Z1316,Z1316⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7804 u40 40) u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3882⟩,⟨⟨(R u4 Z566 4),(R (R Z5707 u126 126) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1574 u32 32),(R Z7076 u40 40),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u53 Z2763 53),(R (R Z4578 u60 60) u124 124)⟩,⟨⟨Z901,Z6182,Z901,Z901⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z7259 u40 40) u95 95),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,(R u57 (R u53 Z3116 53) 57),(R (R (R (R Z4902 u60 60) u78 78) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z5191 u60 60) u124 124) u127 127),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1132,(R Z6787 u40 40),Z1132,Z1132⟩,⟨(R (R Z2268 u48 48) u60 60),Z7567,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3641⟩,⟨⟨(R u68 Z371 68),(R Z5422 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1347,Z6946,Z1347,Z1347⟩,Z2660,(R (R (R Z4040 u60 60) u78 78) u124 124)⟩,⟨⟨(R u77 Z645 77),(R Z5760 u127 127),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1729,Z7118,Z1729,Z1729⟩,(R (R u56 (R Z2880 u40 40) 56) u64 64),(R (R (R Z4728 u60 60) u124 124) u127 127)⟩,⟨⟨Z966,Z6394,Z966,Z966⟩,⟨Z1973,Z7401,Z1973,Z1973⟩,Z3319,Z4938⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5220 u91 91) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1180 u95 95),(R Z6825 u46 46),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u112 Z2375 112),(R Z7648 u46 46),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3763⟩,⟨⟨Z459,(R (R (R Z5478 u60 60) u91 91) u124 124),Z459,Z459⟩,⟨(R Z1471 u13 13),(R Z6989 u47 47),(R Z1471 u13 13),(R Z1471 u13 13)⟩,(R u53 Z2721 53),Z4150⟩,⟨⟨Z713,(R (R (R Z5835 u60 60) u124 124) u126 126),Z713,Z713⟩,⟨Z1799,(R Z7163 u46 46),Z1799,Z1799⟩,(R u121 Z2933 121),(R (R (R Z4796 u60 60) u78 78) u124 124)⟩,⟨⟨(R u68 Z1002 68),Z6526,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2099 57),(R Z7430 u46 46),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3382,(R (R Z5018 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5087 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1064 117),Z6716,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2180,(R (R Z7458 u47 47) u95 95),Z2180,Z2180⟩,Z3503⟩,⟨⟨Z254,(R (R Z5312 u126 126) u127 127),Z254,Z254⟩,⟨(R u121 Z1270 121),(R (R Z6878 u46 46) u47 47),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u128 (R u112 Z2494 112) 128),(R (R Z7763 u46 46) u47 47),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,Z3861⟩,⟨⟨(R Z544 u91 91),(R (R Z5586 u126 126) u127 127),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 Z1537 96),Z7043,(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R u117 Z2751 117),Z4382⟩,⟨⟨(R u65 Z840 65),Z6050,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1863 68),(R Z7232 u40 40),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2982 121),(R (R Z4849 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5147 u103 103) u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1115,Z6740,Z1115,Z1115⟩,⟨Z2224,(R Z7484 u46 46),Z2224,Z2224⟩,Z3586⟩,⟨⟨(R Z333 u103 103),(R Z5388 u126 126),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1325,Z6932,Z1325,Z1325⟩,⟨Z2623,(R (R Z7833 u40 40) u46 46),Z2623,Z2623⟩,Z3886⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5722 u60 60) u103 103) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z7080,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u56 (R u53 Z2807 53) 56),(R (R Z4638 u60 60) u124 124)⟩,⟨⟨(R Z915 u114 114),(R Z6218 u46 46),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1954,(R Z7268 u46 46),Z1954,Z1954⟩,(R u121 (R u117 Z3149 117) 121),Z4909⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5196,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1146,Z6795,Z1146,Z1146⟩,⟨(R u112 Z2275 112),(R Z7582 u40 40),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3710⟩,⟨⟨Z384,(R (R Z5430 u91 91) u127 127),Z384,Z384⟩,⟨Z1366,Z6959,Z1366,Z1366⟩,Z2665,Z4084⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R (R Z5780 u60 60) u124 124),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨Z1743,Z7126,Z1743,Z1743⟩,(R u57 Z2916 57),(R (R Z4750 u78 78) u127 127)⟩,⟨⟨Z970,(R Z6426 u40 40),Z970,Z970⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z7407 u46 46),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,Z3337,(R Z4954 u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5234 u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u56 Z1189 56),(R Z6836 u47 47),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R Z2399 u78 78) u126 126),(R Z7661 u40 40),(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,Z3787⟩,⟨⟨Z482,(R (R (R (R Z5506 u60 60) u91 91) u124 124) u126 126),Z482,Z482⟩,⟨(R u77 Z1481 77),(R (R Z7003 u40 40) u95 95),(R u77 Z1481 77),(R u77 Z1481 77)⟩,(R u53 Z2729 53),Z4198⟩,⟨⟨(R (R Z731 u13 13) u47 47),(R (R (R (R Z5860 u60 60) u114 114) u124 124) u126 126),(R (R Z731 u13 13) u47 47),(R (R Z731 u13 13) u47 47)⟩,⟨Z1815,Z7190,Z1815,Z1815⟩,(R u121 Z2937 121),(R (R Z4801 u78 78) u91 91)⟩,⟨⟨(R u68 Z1010 68),(R (R Z6578 u40 40) u95 95),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2119 121),(R Z7435 u95 95),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3422,(R (R (R Z5044 u60 60) u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5099 u60 60) u91 91) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R Z6722 u95 95),Z1076,Z1076⟩,⟨Z2185,Z7463,Z2185,Z2185⟩,Z3540⟩,⟨⟨(R Z276 u78 78),(R (R Z5325 u91 91) u126 126),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1282 u91 91),Z6890,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u128 (R u112 Z2499 112) 128),(R (R Z7776 u40 40) u95 95),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,Z3874⟩,⟨⟨(R u4 Z551 4),Z5672,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1566,(R Z7050 u47 47),Z1566,Z1566⟩,(R u56 (R u53 Z2755 53) 56),(R Z4490 u114 114)⟩,⟨⟨Z859,Z6082,Z859,Z859⟩,⟨(R u53 Z1885 53),(R Z7239 u95 95),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z3011 57),(R (R Z4867 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5163 u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1122,Z6752,Z1122,Z1122⟩,⟨Z2236,Z7510,Z2236,Z2236⟩,Z3595⟩,⟨⟨(R u4 Z340 4),(R (R Z5409 u60 60) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1331,Z6936,Z1331,Z1331⟩,⟨Z2645,(R (R Z7849 u46 46) u47 47),Z2645,Z2645⟩,(R (R Z3990 u78 78) u91 91)⟩,⟨⟨(R u68 Z592 68),(R (R Z5730 u103 103) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1659,Z7093,Z1659,Z1659⟩,(R u53 Z2817 53),(R (R Z4697 u60 60) u124 124)⟩,⟨⟨Z938,(R Z6326 u40 40),Z938,Z938⟩,⟨Z1962,(R (R Z7280 u40 40) u47 47),Z1962,Z1962⟩,(R (R Z3182 u46 46) u64 64),(R Z4920 u127 127)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5206 u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1156,Z6807,Z1156,Z1156⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z7599 u40 40) u95 95),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3729⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z5452 u91 91) u126 126),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6966,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,(R u56 Z2672 56),(R (R Z4112 u60 60) u124 124)⟩,⟨⟨Z666,(R Z5794 u126 126),Z666,Z666⟩,⟨(R Z1762 u114 114),(R Z7133 u46 46),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u57 Z2922 57),(R (R (R Z4765 u60 60) u78 78) u124 124)⟩,⟨⟨(R u4 Z980 4),Z6450,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u112 Z2067 112),Z7418,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3353,(R (R Z4976 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z5265 u60 60) u103 103) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1210 96),Z6843,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2440,(R Z7676 u40 40),Z2440,Z2440⟩,Z3806⟩,⟨⟨(R Z492 u78 78),(R Z5533 u103 103),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1505,Z7014,Z1505,Z1505⟩,(R u117 Z2737 117),(R Z4254 u91 91)⟩,⟨⟨(R u77 Z742 77),(R (R (R Z5867 u60 60) u124 124) u127 127),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u4 Z1827 4),Z7194,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2941 121),(R (R Z4808 u78 78) u91 91)⟩,⟨⟨(R u68 Z1016 68),(R Z6638 u46 46),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2126 121),(R Z7441 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3460,(R (R (R Z5055 u60 60) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5113 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1093,(R Z6728 u47 47),Z1093,Z1093⟩,⟨Z2189,(R Z7474 u40 40),Z2189,Z2189⟩,Z3548⟩,⟨⟨Z301,(R Z5338 u126 126),Z301,Z301⟩,⟨Z1302,(R Z6897 u46 46),Z1302,Z1302⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3878⟩,⟨⟨(R u4 Z560 4),(R Z5686 u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1570,Z7070,Z1570,Z1570⟩,(R u53 Z2759 53),(R (R (R Z4542 u60 60) u103 103) u124 124)⟩,⟨⟨Z887,Z6142,Z887,Z887⟩,⟨(R u117 Z1914 117),(R Z7248 u95 95),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z3015 57),(R (R (R (R Z4891 u60 60) u78 78) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5171 u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1126,Z6762,Z1126,Z1126⟩,⟨Z2240,(R Z7527 u46 46),Z2240,Z2240⟩,Z3613⟩,⟨⟨(R u68 Z361 68),(R (R Z5417 u126 126) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1338,Z6941,Z1338,Z1338⟩,Z2649,(R Z4032 u78 78)⟩,⟨⟨(R u77 Z639 77),(R (R (R (R Z5750 u60 60) u103 103) u124 124) u126 126),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R u65 Z1698 65),(R Z7109 u95 95),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2821 53),(R (R (R Z4723 u60 60) u124 124) u126 126)⟩,⟨⟨Z947,Z6358,Z947,Z947⟩,⟨Z1968,(R Z7288 u46 46),Z1968,Z1968⟩,(R (R Z3234 u47 47) u64 64),(R (R Z4934 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5211 u91 91) u103 103),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1174,Z6818,Z1174,Z1174⟩,⟨(R u77 Z2325 77),(R Z7637 u40 40),(R u77 Z2325 77),(R u77 Z2325 77)⟩,Z3737⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5470 u60 60) u91 91) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z6976 u40 40),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R (R Z2715 u114 114) u120 120),(R Z4120 u127 127)⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R (R (R Z5815 u60 60) u124 124) u127 127),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨Z1776,(R (R Z7141 u46 46) u95 95),Z1776,Z1776⟩,(R u57 Z2929 57),(R (R (R Z4781 u60 60) u78 78) u124 124)⟩,⟨⟨(R u4 Z987 4),(R Z6480 u46 46),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u57 Z2086 57),(R Z7425 u95 95),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3372,(R (R Z4999 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z5282 u60 60) u124 124),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R u96 Z1219 96),(R (R Z6850 u40 40) u95 95),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u112 Z2484 112),(R (R Z7701 u46 46) u95 95),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3828⟩,⟨⟨Z515,(R (R Z5548 u60 60) u124 124),Z515,Z515⟩,⟨Z1509,(R (R Z7024 u40 40) u47 47),Z1509,Z1509⟩,(R u117 Z2741 117),(R Z4314 u91 91)⟩,⟨⟨Z758,Z5974,Z758,Z758⟩,⟨(R u4 Z1838 4),(R Z7199 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 Z2945 121),(R (R (R Z4823 u60 60) u78 78) u124 124)⟩,⟨⟨(R u53 Z1038 53),(R (R Z6658 u40 40) u46 46),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2161 u46 46),Z7448,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3470,(R (R Z5070 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5080,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1058 117),(R (R Z6690 u46 46) u47 47),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2177,(R (R Z7455 u40 40) u95 95),Z2177,Z2177⟩,Z3491⟩,⟨⟨Z248,(R (R Z5304 u60 60) u124 124),Z248,Z248⟩,⟨(R u57 Z1242 57),(R (R Z6870 u40 40) u46 46),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u128 (R u112 Z2490 112) 128),(R (R Z7738 u47 47) u95 95),(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,Z3835⟩,⟨⟨(R Z540 u91 91),(R (R Z5578 u60 60) u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1520,Z7038,Z1520,Z1520⟩,(R u117 Z2748 117),(R (R Z4346 u91 91) u114 114)⟩,⟨⟨(R u112 (R u96 Z804 96) 112),(R Z6014 u46 46),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨(R u68 Z1857 68),(R Z7221 u40 40),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2954 57),(R (R (R Z4846 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5140 u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1110,Z6736,Z1110,Z1110⟩,⟨Z2220,(R Z7480 u47 47),Z2220,Z2220⟩,Z3582⟩,⟨⟨(R Z329 u103 103),(R (R Z5371 u103 103) u126 126),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1317,(R Z6911 u40 40),Z1317,Z1317⟩,⟨Z2576,(R Z7806 u40 40),Z2576,Z2576⟩,Z3883⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5714 u60 60) u103 103) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z7077,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,(R u117 Z2789 117),(R (R Z4579 u60 60) u124 124)⟩,⟨⟨Z911,Z6206,Z911,Z911⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z7261 u46 46) u95 95),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R u57 (R u53 Z3122 53) 57),(R (R (R Z4903 u78 78) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5192 u126 126) u127 127),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1134,(R Z6789 u46 46),Z1134,Z1134⟩,⟨(R u112 Z2269 112),(R Z7574 u46 46),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3671⟩,⟨⟨(R u68 Z372 68),(R (R Z5425 u91 91) u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1349,Z6952,Z1349,Z1349⟩,Z2661,Z4056⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R Z5765 u60 60) u124 124),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1734,(R Z7122 u40 40),Z1734,Z1734⟩,(R (R u56 Z2881 56) u64 64),(R (R Z4732 u126 126) u127 127)⟩,⟨⟨(R Z967 u91 91),Z6402,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1974,(R Z7402 u95 95),Z1974,Z1974⟩,Z3331,(R (R Z4949 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5221 u91 91) u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1181 u95 95),(R Z6826 u47 47),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u112 Z2376 112),(R (R Z7654 u40 40) u95 95),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3775⟩,⟨⟨Z462,(R (R (R Z5485 u60 60) u91 91) u124 124),Z462,Z462⟩,⟨(R Z1472 u13 13),(R Z6992 u95 95),(R Z1472 u13 13),(R Z1472 u13 13)⟩,(R u53 Z2724 53),(R (R Z4178 u60 60) u124 124)⟩,⟨⟨Z722,(R (R (R Z5836 u60 60) u124 124) u127 127),Z722,Z722⟩,⟨Z1805,(R (R Z7167 u46 46) u47 47),Z1805,Z1805⟩,(R u121 Z2934 121),(R (R Z4797 u78 78) u126 126)⟩,⟨⟨(R u68 Z1004 68),(R Z6546 u40 40),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2112 121),(R Z7431 u47 47),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3388,(R (R Z5026 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5088 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1065 117),Z6718,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2182,(R Z7459 u95 95),Z2182,Z2182⟩,Z3527⟩,⟨⟨Z264,(R Z5315 u91 91),Z264,Z264⟩,⟨(R u121 Z1271 121),(R Z6879 u46 46),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2495 112),(R Z7764 u46 46),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3866⟩,⟨⟨(R Z545 u91 91),(R Z5655 u103 103),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z7047 u40 40),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,(R u117 Z2752 117),(R (R Z4410 u60 60) u124 124)⟩,⟨⟨(R u65 Z845 65),Z6054,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z7233,Z1871,Z1871⟩,(R (R (R Z2998 u114 114) u124 124) u126 126),(R (R (R (R Z4856 u60 60) u78 78) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5154 u60 60) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1116,(R Z6744 u46 46),Z1116,Z1116⟩,⟨Z2225,Z7501,Z2225,Z2225⟩,Z3589⟩,⟨⟨Z334,(R (R Z5394 u60 60) u124 124),Z334,Z334⟩,⟨Z1326,Z6933,Z1326,Z1326⟩,⟨Z2634,(R Z7835 u40 40),Z2634,Z2634⟩,(R Z3978 u78 78)⟩,⟨⟨(R u68 Z583 68),(R (R Z5723 u103 103) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z7084,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R u56 (R u53 Z2808 53) 56),(R (R Z4640 u60 60) u124 124)⟩,⟨⟨(R Z916 u114 114),(R Z6220 u46 46),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1955,(R Z7272 u40 40),Z1955,Z1955⟩,(R (R Z3179 u46 46) u64 64),(R Z4910 u103 103)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5197 u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1151,Z6798,Z1151,Z1151⟩,⟨(R u112 Z2279 112),(R Z7584 u46 46),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3713⟩,⟨⟨Z387,(R (R Z5443 u91 91) u103 103),Z387,Z387⟩,⟨Z1367,Z6960,Z1367,Z1367⟩,Z2666,Z4088⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R (R (R Z5786 u60 60) u124 124) u126 126),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨Z1749,(R Z7128 u95 95),Z1749,Z1749⟩,(R u57 Z2917 57),(R Z4752 u78 78)⟩,⟨⟨(R u4 Z973 4),Z6430,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2000 u40 40),(R Z7408 u47 47),(R Z2000 u40 40),(R Z2000 u40 40)⟩,Z3341,(R (R (R Z4963 u60 60) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5250,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u56 Z1192 56),(R Z6839 u95 95),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R u112 Z2428 112),(R Z7667 u40 40),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3789⟩,⟨⟨(R Z487 u78 78),(R (R (R (R Z5507 u60 60) u91 91) u124 124) u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u77 Z1490 77),(R (R Z7005 u46 46) u95 95),(R u77 Z1490 77),(R u77 Z1490 77)⟩,(R u53 Z2732 53),Z4206⟩,⟨⟨(R u77 Z732 77),(R (R (R (R Z5861 u60 60) u114 114) u124 124) u127 127),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R Z1817 u103 103),Z7191,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u121 Z2938 121),(R (R Z4803 u78 78) u91 91)⟩,⟨⟨(R u68 Z1012 68),(R Z6614 u46 46),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2121 121),(R Z7438 u40 40),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3424,(R (R Z5046 u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5100 u91 91) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1087,(R Z6725 u40 40),Z1087,Z1087⟩,⟨Z2186,Z7466,Z2186,Z2186⟩,Z3545⟩,⟨⟨(R Z279 u78 78),(R (R Z5326 u91 91) u127 127),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1288,(R Z6892 u95 95),Z1288,Z1288⟩,⟨(R u128 (R u112 Z2500 112) 128),(R (R (R Z7783 u40 40) u46 46) u95 95),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3875⟩,⟨⟨(R u4 Z554 4),(R (R Z5677 u60 60) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1567,Z7051,Z1567,Z1567⟩,(R u56 (R u53 Z2756 53) 56),(R (R Z4501 u60 60) u124 124)⟩,⟨⟨Z864,(R Z6086 u46 46),Z864,Z864⟩,⟨(R u117 Z1903 117),(R Z7242 u40 40),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z3012 57),(R (R (R Z4873 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5164 u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1123,Z6754,Z1123,Z1123⟩,⟨Z2237,(R Z7518 u46 46),Z2237,Z2237⟩,Z3596⟩,⟨⟨(R u4 Z345 4),(R Z5411 u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1335,Z6938,Z1335,Z1335⟩,Z2646,(R Z4010 u78 78)⟩,⟨⟨Z595,(R (R Z5731 u103 103) u127 127),Z595,Z595⟩,⟨(R u65 Z1689 65),(R Z7098 u95 95),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2818 53),(R (R Z4698 u60 60) u124 124)⟩,⟨⟨Z940,(R Z6334 u46 46),Z940,Z940⟩,⟨Z1963,(R Z7283 u46 46),Z1963,Z1963⟩,(R Z3183 u46 46),Z4921⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5207 u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1158,(R Z6809 u95 95),Z1158,Z1158⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R Z7601 u46 46) u95 95),(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,Z3732⟩,⟨⟨(R u65 Z421 65),(R (R Z5455 u91 91) u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z6967 u46 46),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,(R u56 Z2678 56),(R Z4116 u126 126)⟩,⟨⟨Z669,(R (R (R Z5804 u60 60) u114 114) u124 124),Z669,Z669⟩,⟨(R Z1763 u114 114),(R Z7134 u47 47),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u57 Z2926 57),(R (R Z4766 u78 78) u126 126)⟩,⟨⟨(R u4 Z982 4),(R Z6470 u40 40),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u112 Z2071 112),(R Z7419 u46 46),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3355,(R Z4977 u126 126)⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z5267 u103 103) u127 127),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1211,(R Z6844 u46 46),Z1211,Z1211⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z7693 u46 46),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3823⟩,⟨⟨Z493,(R (R (R Z5539 u60 60) u103 103) u124 124),Z493,Z493⟩,⟨Z1506,(R Z7016 u40 40),Z1506,Z1506⟩,(R u117 Z2738 117),Z4274⟩,⟨⟨(R u77 Z744 77),(R (R Z5868 u126 126) u127 127),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨(R u4 Z1828 4),(R Z7196 u40 40),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 Z2942 121),(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124)⟩,⟨⟨Z1023,(R Z6642 u47 47),Z1023,Z1023⟩,⟨(R u121 Z2128 121),(R Z7444 u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3465,(R (R Z5056 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5114 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1098,Z6731,Z1098,Z1098⟩,⟨Z2198,(R (R Z7475 u40 40) u46 46),Z2198,Z2198⟩,Z3550⟩,⟨⟨Z302,(R Z5339 u127 127),Z302,Z302⟩,⟨Z1303,(R Z6898 u47 47),Z1303,Z1303⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7794 u47 47) u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3879⟩,⟨⟨(R u4 Z561 4),(R (R Z5699 u60 60) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1571,Z7071,Z1571,Z1571⟩,(R u53 Z2760 53),(R (R Z4552 u103 103) u127 127)⟩,⟨⟨Z888,(R Z6146 u40 40),Z888,Z888⟩,⟨(R u117 Z1917 117),(R Z7251 u40 40),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z3039 121),(R (R (R Z4893 u78 78) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5180 u60 60) u114 114) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1127,Z6781,Z1127,Z1127⟩,⟨Z2241,(R Z7528 u47 47),Z2241,Z2241⟩,Z3620⟩,⟨⟨(R u68 Z365 68),(R Z5419 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1339,(R Z6942 u46 46),Z1339,Z1339⟩,Z2657,(R (R (R Z4037 u60 60) u78 78) u124 124)⟩,⟨⟨(R u77 Z640 77),(R (R (R (R Z5751 u60 60) u103 103) u124 124) u127 127),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨(R u65 Z1700 65),(R Z7112 u40 40),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2822 53),(R (R (R Z4725 u60 60) u124 124) u127 127)⟩,⟨⟨Z950,(R Z6378 u40 40),Z950,Z950⟩,⟨Z1970,(R Z7290 u47 47),Z1970,Z1970⟩,(R (R Z3235 u47 47) u64 64),(R Z4935 u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5212 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1176 u95 95),Z6819,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u77 Z2328 77),(R Z7639 u46 46),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3738⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z5471 u91 91) u126 126),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1447,(R Z6978 u46 46),Z1447,Z1447⟩,(R (R Z2716 u114 114) u124 124),Z4122⟩,⟨⟨Z705,(R (R (R Z5825 u60 60) u114 114) u124 124),Z705,Z705⟩,⟨Z1782,(R (R Z7142 u47 47) u95 95),Z1782,Z1782⟩,(R u121 Z2930 121),(R (R Z4782 u78 78) u126 126)⟩,⟨⟨(R u4 Z989 4),Z6486,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2089 57),Z7426,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3373,(R Z5001 u127 127)⟩⟩,⟨⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z5289 u60 60) u124 124),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨(R u96 Z1222 96),(R (R Z6852 u46 46) u95 95),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u112 Z2485 112),(R (R Z7702 u47 47) u95 95),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3829⟩,⟨⟨Z518,Z5551,Z518,Z518⟩,⟨Z1510,(R Z7025 u40 40),Z1510,Z1510⟩,(R u117 Z2743 117),(R Z4322 u91 91)⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z5982,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u68 Z1848 68),Z7200,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2946,(R (R Z4824 u78 78) u126 126)⟩,⟨⟨(R u53 Z1041 53),(R (R Z6662 u40 40) u47 47),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2166,(R Z7449 u46 46),Z2166,Z2166⟩,Z3471,(R Z5071 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5085 u60 60) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1059 117),(R Z6694 u46 46),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2178,(R Z7456 u95 95),Z2178,Z2178⟩,Z3496⟩,⟨⟨Z250,(R (R (R Z5310 u60 60) u124 124) u126 126),Z250,Z250⟩,⟨(R u57 Z1248 57),(R (R Z6871 u40 40) u47 47),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2491 112),(R (R Z7755 u40 40) u46 46),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3837⟩,⟨⟨Z541,(R (R (R Z5584 u60 60) u124 124) u126 126),Z541,Z541⟩,⟨(R u96 Z1527 96),Z7041,(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u117 Z2749 117),(R (R (R Z4358 u60 60) u91 91) u124 124)⟩,⟨⟨Z811,(R Z6018 u47 47),Z811,Z811⟩,⟨(R u68 Z1859 68),Z7222,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2955 57),(R (R Z4847 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5145 u60 60) u103 103) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1113,Z6737,Z1113,Z1113⟩,⟨Z2221,Z7481,Z2221,Z2221⟩,Z3583⟩,⟨⟨(R Z330 u103 103),(R (R Z5379 u60 60) u124 124),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1320,(R Z6913 u46 46),Z1320,Z1320⟩,⟨Z2585,(R Z7821 u40 40),Z2585,Z2585⟩,Z3884⟩,⟨⟨(R u68 Z577 68),(R (R Z5716 u103 103) u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z7078 u46 46),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R Z4609 u60 60) u124 124)⟩,⟨⟨(R Z913 u114 114),(R Z6210 u40 40),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1949 u46 46),(R (R Z7262 u47 47) u95 95),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 (R u53 Z3123 53) 57),Z4905⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5193 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1135,(R Z6790 u47 47),Z1135,Z1135⟩,⟨Z2272,(R Z7575 u47 47),Z2272,Z2272⟩,Z3675⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5428 u60 60) u91 91) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1358,(R Z6956 u47 47),Z1358,Z1358⟩,Z2662,(R Z4062 u91 91)⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R Z5767 u127 127),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨Z1735,Z7123,Z1735,Z1735⟩,(R (R u56 (R Z2883 u40 40) 56) u64 64),(R (R Z4736 u78 78) u91 91)⟩,⟨⟨(R Z968 u91 91),Z6406,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1975,(R Z7405 u40 40),Z1975,Z1975⟩,Z3333,(R Z4950 u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5232 u60 60) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,Z6829,Z1182,Z1182⟩,⟨Z2379,(R (R Z7656 u46 46) u95 95),Z2379,Z2379⟩,Z3778⟩,⟨⟨Z464,(R (R (R (R Z5496 u60 60) u91 91) u114 114) u124 124),Z464,Z464⟩,⟨(R Z1473 u13 13),(R Z6997 u46 46),(R Z1473 u13 13),(R Z1473 u13 13)⟩,(R u53 Z2725 53),Z4190⟩,⟨⟨(R (R Z728 u13 13) u47 47),(R (R Z5837 u126 126) u127 127),(R (R Z728 u13 13) u47 47),(R (R Z728 u13 13) u47 47)⟩,⟨(R Z1813 u103 103),(R Z7168 u46 46),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u121 Z2935 121),(R (R Z4798 u78 78) u127 127)⟩,⟨⟨(R u68 Z1006 68),Z6550,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2115 121),Z7432,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3413,(R (R Z5033 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5091 u91 91) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1067 117),Z6719,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2183,Z7461,Z2183,Z2183⟩,Z3531⟩,⟨⟨Z270,(R Z5318 u91 91),Z270,Z270⟩,⟨(R u121 Z1279 121),Z6888,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u128 (R u112 Z2496 112) 128),(R (R Z7770 u40 40) u95 95),(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,Z3868⟩,⟨⟨Z546,(R (R (R Z5660 u60 60) u103 103) u124 124),Z546,Z546⟩,⟨Z1564,Z7048,Z1564,Z1564⟩,Z2753,(R Z4470 u103 103)⟩,⟨⟨(R u65 Z849 65),Z6074,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1874 53),(R Z7234 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2999,(R (R (R Z4858 u78 78) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5157,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1119,(R Z6745 u47 47),Z1119,Z1119⟩,⟨Z2230,(R Z7506 u40 40),Z2230,Z2230⟩,Z3591⟩,⟨⟨(R u4 Z335 4),(R Z5396 u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1328,Z6934,Z1328,Z1328⟩,⟨Z2635,(R (R (R Z7837 u40 40) u46 46) u47 47),Z2635,Z2635⟩,(R Z3986 u78 78)⟩,⟨⟨(R u68 Z586 68),(R (R Z5724 u103 103) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z7087,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u56 (R u53 Z2809 53) 56),(R (R (R Z4681 u60 60) u114 114) u124 124)⟩,⟨⟨Z917,(R Z6222 u47 47),Z917,Z917⟩,⟨Z1959,(R Z7278 u40 40),Z1959,Z1959⟩,(R Z3180 u64 64),(R (R Z4918 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5200,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1153,(R Z6800 u40 40),Z1153,Z1153⟩,⟨(R u112 Z2281 112),Z7586,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3719⟩,⟨⟨(R u1 Z389 1),(R Z5446 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,Z6961,Z1394,Z1394⟩,(R u56 Z2667 56),Z4092⟩,⟨⟨Z663,(R (R (R Z5787 u60 60) u124 124) u127 127),Z663,Z663⟩,⟨Z1760,Z7129,Z1760,Z1760⟩,(R u57 Z2918 57),(R Z4754 u78 78)⟩,⟨⟨(R u4 Z976 4),(R Z6434 u46 46),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2001 u40 40) u47 47),Z7411,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,Z3351,(R (R Z4965 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R Z5256 u126 126),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨(R Z1203 u32 32),Z6840,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u112 Z2431 112),(R Z7673 u40 40),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3801⟩,⟨⟨(R Z488 u78 78),(R (R (R Z5508 u91 91) u126 126) u127 127),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1495 u95 95),(R (R Z7006 u47 47) u95 95),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u53 Z2735 53),Z4214⟩,⟨⟨(R u77 Z733 77),(R (R (R Z5862 u114 114) u126 126) u127 127),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1818,Z7192,Z1818,Z1818⟩,(R u121 Z2939 121),(R (R Z4804 u78 78) u91 91)⟩,⟨⟨(R u68 Z1013 68),(R Z6618 u47 47),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2123 121),Z7439,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3428,(R (R Z5048 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5101 u91 91) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,Z6726,Z1088,Z1088⟩,⟨Z2187,(R Z7468 u40 40),Z2187,Z2187⟩,Z3546⟩,⟨⟨(R Z280 u78 78),(R Z5329 u103 103),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1299,(R Z6895 u40 40),Z1299,Z1299⟩,⟨(R u112 Z2502 112),(R (R (R Z7784 u40 40) u47 47) u95 95),(R u112 Z2502 112),(R u112 Z2502 112)⟩,Z3876⟩,⟨⟨(R u4 Z555 4),(R (R Z5684 u60 60) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1568,Z7068,Z1568,Z1568⟩,(R u56 (R u53 Z2757 53) 56),(R (R Z4502 u60 60) u124 124)⟩,⟨⟨Z882,(R Z6090 u47 47),Z882,Z882⟩,⟨(R u117 Z1905 117),(R Z7244 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z3013 57),(R (R Z4875 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5169 u60 60) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1124,(R Z6760 u46 46),Z1124,Z1124⟩,⟨Z2238,Z7520,Z2238,Z2238⟩,Z3606⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5415 u60 60) u124 124) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1336,Z6939,Z1336,Z1336⟩,Z2647,(R Z4016 u78 78)⟩,⟨⟨(R u77 Z637 77),(R (R (R (R Z5740 u60 60) u103 103) u114 114) u124 124),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u65 Z1692 65),(R Z7103 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2819 53),(R (R (R Z4721 u60 60) u124 124) u126 126)⟩,⟨⟨Z941,Z6350,Z941,Z941⟩,⟨Z1965,(R Z7284 u47 47),Z1965,Z1965⟩,(R (R Z3232 u47 47) u64 64),Z4923⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5208 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1161,(R Z6812 u40 40),Z1161,Z1161⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R Z7602 u47 47) u95 95),(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,Z3733⟩,⟨⟨(R u65 Z422 65),(R (R Z5456 u91 91) u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1431 96),(R Z6968 u47 47),(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z4118 u127 127)⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R (R Z5808 u60 60) u124 124),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨(R Z1764 u114 114),Z7135,(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R u57 Z2927 57),(R (R Z4767 u78 78) u127 127)⟩,⟨⟨(R u4 Z984 4),Z6474,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z2079 u103 103) u120 120),Z7423,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3357,(R Z4978 u127 127)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5274 u60 60) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1213 96),(R Z6845 u47 47),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u112 Z2481 112),(R Z7694 u47 47),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3826⟩,⟨⟨Z512,(R (R Z5540 u103 103) u126 126),Z512,Z512⟩,⟨Z1507,(R Z7018 u46 46),Z1507,Z1507⟩,(R u117 Z2739 117),(R (R Z4302 u60 60) u124 124)⟩,⟨⟨(R u77 Z746 77),(R (R (R (R Z5872 u60 60) u124 124) u126 126) u127 127),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R u4 Z1833 4),Z7197,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2943 121),(R (R (R Z4811 u78 78) u91 91) u126 126)⟩,⟨⟨(R u53 Z1027 53),Z6646,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2136,Z7445,Z2136,Z2136⟩,Z3467,(R Z5058 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5135 u60 60) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1100,Z6733,Z1100,Z1100⟩,⟨(R Z2212 u47 47),(R (R Z7476 u40 40) u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3566⟩,⟨⟨Z310,Z5355,Z310,Z310⟩,⟨Z1305,Z6906,Z1305,Z1305⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7797 u40 40),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3880⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5705 u60 60) u124 124) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1572,Z7072,Z1572,Z1572⟩,(R u53 Z2761 53),(R Z4566 u114 114)⟩,⟨⟨Z891,Z6150,Z891,Z891⟩,⟨(R Z1919 u103 103),(R Z7253 u46 46),(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z4895 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5184 u60 60) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1128,Z6783,Z1128,Z1128⟩,⟨(R Z2264 u48 48),(R (R Z7536 u47 47) u95 95),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3632⟩,⟨⟨(R u68 Z366 68),(R (R Z5420 u91 91) u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1340,(R Z6943 u47 47),Z1340,Z1340⟩,Z2658,(R (R (R Z4038 u60 60) u78 78) u124 124)⟩,⟨⟨(R u77 Z641 77),(R (R (R Z5752 u103 103) u126 126) u127 127),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1706,(R Z7114 u46 46),Z1706,Z1706⟩,(R u117 Z2845 117),(R (R (R Z4726 u60 60) u124 124) u127 127)⟩,⟨⟨Z956,Z6382,Z956,Z956⟩,⟨Z1971,Z7399,Z1971,Z1971⟩,(R Z3237 u47 47),(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5213 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1177 u95 95),(R Z6820 u95 95),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u77 Z2330 77),Z7641,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3739⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z5473 u91 91),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1469,(R Z6979 u47 47),Z1469,Z1469⟩,(R (R Z2717 u120 120) u124 124),Z4126⟩,⟨⟨Z710,(R (R Z5827 u114 114) u127 127),Z710,Z710⟩,⟨Z1793,(R (R Z7159 u40 40) u46 46),Z1793,Z1793⟩,(R u121 Z2931 121),(R (R Z4783 u78 78) u127 127)⟩,⟨⟨(R u4 Z990 4),Z6514,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u57 Z2095 57),(R Z7428 u40 40),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3375,(R (R (R Z5009 u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨Z228,(R Z5290 u126 126),Z228,Z228⟩,⟨(R Z1231 u120 120),(R (R Z6853 u47 47) u95 95),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u128 (R u112 Z2486 112) 128),(R (R Z7719 u40 40) u46 46),(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,Z3830⟩,⟨⟨Z523,(R (R Z5556 u60 60) u124 124),Z523,Z523⟩,⟨Z1517,(R Z7028 u47 47),Z1517,Z1517⟩,(R u117 Z2744 117),(R (R Z4326 u91 91) u103 103)⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z6002,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u68 Z1851 68),(R Z7211 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2951 57),(R (R Z4825 u78 78) u127 127)⟩,⟨⟨(R u53 Z1043 53),(R Z6666 u40 40),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2173,(R Z7450 u47 47),Z2173,Z2173⟩,Z3472,(R Z5072 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21173 ok21173)
