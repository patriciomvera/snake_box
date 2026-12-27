import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s19839 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 113261375242286) (lf 90117) (lf 90117)) (node (lf 62125695672337) (lf 140751984590860) (lf 62125695672337) (lf 62125695672337)) (node (lf 12913288357382309134366) (lf 7969876242132420296752) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3227943)) (node (node (lf 9887797121270329483268) (lf 1144016568390221882) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8389107771) (lf 1153030365788028942) (lf 8389107771) (lf 8389107771)) (lf 893003) (lf 3391851)) (node (node (lf 12550660235) (lf 15233974292) (lf 12550660235) (lf 12550660235)) (node (lf 56630687948871) (lf 118757322850336) (lf 56630687948871) (lf 56630687948871)) (lf 811059) (lf 98964972421172)) (node (node (lf 11879653541) (lf 1022435875822960708) (lf 11879653541) (lf 11879653541)) (node (lf 62127843418129) (lf 114354578489376) (lf 62127843418129) (lf 62127843418129)) (lf 1711436586065756268) (lf 1106044))) (node (node (node (lf 1335431) (lf 12080218164) (lf 1335431) (lf 1335431)) (node (lf 12550824083) (lf 82472902033422) (lf 12550824083) (lf 12550824083)) (node (lf 1876069) (lf 7674701319752812838968) (lf 1876069) (lf 1876069)) (lf 3375425)) (node (node (lf 1140973581) (lf 113258019897422) (lf 1140973581) (lf 1140973581)) (node (lf 4228243487) (lf 118757322850324) (lf 4228243487) (lf 4228243487)) (lf 1958091) (lf 3449251)) (node (node (lf 105014031999119) (lf 6644269088) (lf 105014031999119) (lf 105014031999119)) (node (lf 7047028807) (lf 101165136576568) (lf 7047028807) (lf 7047028807)) (lf 8121131061) (lf 442375)) (node (node (lf 12550758563) (lf 10066493452) (lf 12550758563) (lf 12550758563)) (node (lf 14564352197) (lf 140751984590880) (lf 14564352197) (lf 14564352197)) (lf 140203773386943) (lf 98966650126366))) (node (node (node (lf 122887) (lf 622646) (lf 122887) (lf 122887)) (node (lf 31339772796967) (lf 7674584203072756809742) (lf 31339772796967) (lf 31339772796967)) (node (lf 108203214782563297027211302) (lf 1044953867785797692) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490127)) (node (node (lf 1237139) (lf 16643981402) (lf 1237139) (lf 1237139)) (node (lf 139650796044462) (lf 828759092217905172) (lf 139650796044462) (lf 139650796044462)) (lf 7315497005) (lf 3506559)) (node (node (lf 99517413499043) (lf 936839988602601510) (lf 99517413499043) (lf 99517413499043)) (node (lf 12249124497688531386436) (lf 140750777139270) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16712130791) (lf 1089612)) (node (node (lf 1433647) (lf 122055857782796) (lf 1433647) (lf 1433647)) (node (lf 135804653068439) (lf 7969885242734605287460) (lf 135804653068439) (lf 135804653068439)) (lf 3547567) (lf 9150368781461153497132))) (node (node (node (lf 1253511) (lf 102262098198586) (lf 1253511) (lf 1253511)) (node (lf 136351858458776) (lf 7674674275065304383502) (lf 136351858458776) (lf 136351858458776)) (node (lf 66527500754985) (lf 1153049061109858372) (lf 66527500754985) (lf 66527500754985)) (lf 3490139)) (node (node (lf 2214797333) (lf 139654620758136) (lf 2214797333) (lf 2214797333)) (node (lf 1441185969645944864) (lf 936856480001851412) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 16040911023) (lf 11543830572)) (node (node (lf 1035923583015338118) (lf 104460248924220) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122609573945487) (lf 792724797103849504) (lf 122609573945487) (lf 122609573945487)) (lf 136905775325369) (lf 1089626)) (node (node (lf 105015240155279) (lf 882802288551657484) (lf 105015240155279) (lf 105015240155279)) (node (lf 12765696389844703002698) (lf 8560262118987189125158) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3178773) (lf 125355869110316)))) (node (node (node (node (lf 286727) (lf 126455514972206) (lf 286727) (lf 286727)) (node (lf 797232803100295312) (lf 738668406630416398) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 140202699514015) (lf 8560226095687728234544) (lf 140202699514015) (lf 140202699514015)) (lf 3408183)) (node (node (lf 81605370651179753903570950) (lf 117655261069388) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8389107765) (lf 8560262105793049591822) (lf 8389107765) (lf 8389107765)) (lf 909355) (lf 3408241)) (node (node (lf 52229017165839) (lf 6644269076) (lf 52229017165839) (lf 52229017165839)) (node (lf 98531217821735768159698950) (lf 882795696984981540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023651) (lf 12080021511)) (node (node (lf 15637815465) (lf 1044959922079203408) (lf 15637815465) (lf 15637815465)) (node (lf 14027440272) (lf 17180360736) (lf 14027440272) (lf 14027440272)) (lf 14020088513050675347516) (lf 125353252061284))) (node (node (node (lf 1597579) (lf 12080332852) (lf 1597579) (lf 1597579)) (node (lf 33538930286613) (lf 140747555848206) (lf 33538930286613) (lf 33538930286613)) (node (lf 130307766132933) (lf 1153043562746331192) (lf 130307766132933) (lf 130307766132933)) (lf 3547567)) (node (node (lf 2214731789) (lf 136353267253326) (lf 2214731789) (lf 2214731789)) (node (lf 34638576148511) (lf 4026794004) (lf 34638576148511) (lf 34638576148511)) (lf 2056395) (lf 3375485)) (node (node (lf 2214846481) (lf 138002668584992) (lf 2214846481) (lf 2214846481)) (node (lf 5973352521) (lf 972878684648833080) (lf 5973352521) (lf 5973352521)) (lf 2023543) (lf 9060614198)) (node (node (lf 26941055082509) (lf 101158828015628) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 7969741127546529169444) (lf 1761367) (lf 1761367)) (lf 9445881521099197104318) (lf 102265185058846))) (node (node (node (lf 1237127) (lf 14362001462) (lf 1237127) (lf 1237127)) (node (lf 1515577) (lf 7674593210272011567118) (lf 1515577) (lf 1515577)) (node (lf 128108608413863) (lf 1153030369009254462) (lf 128108608413863) (lf 128108608413863)) (lf 3424599)) (node (node (lf 1728659) (lf 126459138850916) (lf 1728659) (lf 1728659)) (node (lf 4228358201) (lf 972874282441244692) (lf 4228358201) (lf 4228358201)) (lf 7584211047) (lf 927828393717252126)) (node (node (lf 6641602578041397330052) (lf 96763667513392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535523106831) (lf 999917874599149656) (lf 44535523106831) (lf 44535523106831)) (lf 16577781975) (lf 8926396492)) (node (node (lf 26941189316623) (lf 101158828113932) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076770979996205891734) (lf 7674638259462424887334) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227913) (lf 98967589650476))) (node (node (node (lf 1384581) (lf 12482986042) (lf 1384581) (lf 1384581)) (node (lf 1531963) (lf 936826793187835918) (lf 1531963) (lf 1531963)) (node (lf 66528037642281) (lf 1153043563685855302) (lf 66528037642281) (lf 66528037642281)) (lf 3514795)) (node (node (lf 5972959257) (lf 16845135932) (lf 5972959257) (lf 5972959257)) (node (lf 13624713411) (lf 999913472794427412) (lf 13624713411) (lf 13624713411)) (lf 62129454063665) (lf 95666437537838)) (node (node (lf 3825541159) (lf 108858295500860) (lf 3825541159) (lf 3825541159)) (node (lf 131405532684431) (lf 855780690384781344) (lf 131405532684431) (lf 131405532684431)) (lf 136904835801273) (lf 136348502523994)) (node (node (lf 7010555477762724118670) (lf 140749299908620) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12765696389844703002698) (lf 7231952435987167510576) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3326229) (lf 139649520484396)))) (node (node (node (node (lf 548883) (lf 139649654702126) (lf 548883) (lf 548883)) (node (lf 1466419) (lf 882783596853755918) (lf 1466419) (lf 1466419)) (node (lf 827491) (lf 1153040263674527792) (lf 827491) (lf 827491)) (lf 3359035)) (node (node (lf 113810124955787) (lf 16643981388) (lf 113810124955787) (lf 113810124955787)) (node (lf 1564735) (lf 10066591764) (lf 1564735) (lf 1564735)) (lf 109412288176133264657432618) (lf 3506545)) (node (node (lf 10551960982613844549646) (lf 17181728788) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 127008023109831) (lf 96767090065456) (lf 127008023109831) (lf 127008023109831)) (lf 2056403) (lf 1116991671687872519)) (node (node (lf 3959791659) (lf 1130525566756962392) (lf 3959791659) (lf 3959791659)) (node (lf 1728595) (lf 972885277557686304) (lf 1728595) (lf 1728595)) (lf 14093884496544902398014) (lf 1117019160485757030))) (node (node (node (lf 7158066364012550996100) (lf 12080513076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93091568025198314593337380) (lf 828740400520101902) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1062977070778040484) (lf 999903577189630012) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3342661)) (node (node (lf 5436088337) (lf 125358687682646) (lf 5436088337) (lf 5436088337)) (node (lf 34638307647519) (lf 792723697592205332) (lf 34638307647519) (lf 34638307647519)) (lf 7584194661) (lf 3473789)) (node (node (lf 12013838499) (lf 1022418281489170468) (lf 12013838499) (lf 12013838499)) (node (lf 5302231115) (lf 104463671476284) (lf 5302231115) (lf 5302231115)) (lf 8121147447) (lf 102263641702458)) (node (node (lf 97318390292645) (lf 127550328307724) (lf 97318390292645) (lf 97318390292645)) (node (lf 12618104422856315822162) (lf 8560081973902582349860) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 2105598) (lf 113260301500446))) (node (node (node (lf 335879) (lf 15301640246) (lf 335879) (lf 335879)) (node (lf 8120639543) (lf 7010555459613533536270) (lf 8120639543) (lf 8120639543)) (node (lf 8781695141208057757862) (lf 1153043563148984382) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3227993)) (node (node (lf 118208171548823) (lf 139653278580836) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228325409) (lf 936849882931986452) (lf 4228325409) (lf 4228325409)) (lf 8523735143) (lf 86870345089054)) (node (node (lf 56628540203047) (lf 936845487771353136) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364581849158054887438) (lf 140752387752030) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 13872496543863466164312) (lf 13825064965)) (node (node (lf 91277957943850287122169894) (lf 17180131340) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1549287205854838808) (lf 140748628918310) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3244301) (lf 837764093791649836))) (node (node (node (lf 756688309946728580) (lf 126456320278586) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 11585104751533025091626) (lf 7305793436785970806798) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 136904835899561) (lf 1153049061915164752) (lf 136904835899561) (lf 136904835899561)) (lf 3408231)) (node (node (lf 14564139161) (lf 17181728780) (lf 14564139161) (lf 14564139161)) (node (lf 8338874188302428700867) (lf 140751984590868) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 974965) (lf 11678048302)) (node (node (lf 7046766629) (lf 127550328954940) (lf 7046766629) (lf 7046766629)) (node (lf 8781650092566125297806) (lf 1044931877552914464) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1121531562716496056) (lf 1089648)) (node (node (lf 8781505959783715618958) (lf 114354578489356) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232909938719) (lf 1153022671488221232) (lf 52232909938719) (lf 52232909938719)) (lf 3211553) (lf 98967723868206)))) (node (node (node (node (lf 1335429) (lf 98964368441396) (lf 1335429) (lf 1335429)) (node (lf 12550840499) (lf 140747017977870) (lf 12550840499) (lf 12550840499)) (node (lf 1876195) (lf 936849882932019256) (lf 1876195) (lf 1876195)) (lf 3506491)) (node (node (lf 7600842263877932630150) (lf 139646433361996) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8523341883) (lf 104463671476244) (lf 8523341883) (lf 8523341883)) (lf 1941707) (lf 3252619)) (node (node (lf 14966579351) (lf 15234940988) (lf 14966579351) (lf 14966579351)) (node (lf 1035945575865442438) (lf 972874286602321968) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1728691) (lf 102263507337270)) (node (node (lf 12550774955) (lf 82472901656588) (lf 12550774955) (lf 12550774955)) (node (lf 1728659) (lf 972891874627551264) (lf 1728659) (lf 1728659)) (lf 141304358887647) (lf 6862963501421172195358))) (node (node (node (lf 303109) (lf 1144013269855338548) (lf 303109) (lf 303109)) (node (lf 12349513906) (lf 936826793187606542) (lf 12349513906) (lf 12349513906)) (node (lf 1892455) (lf 140750776483900) (lf 1892455) (lf 1892455)) (lf 3342663)) (node (node (lf 14027202705) (lf 139652339056726) (lf 14027202705) (lf 14027202705)) (node (lf 140200551866543) (lf 792724797103849492) (lf 140200551866543) (lf 140200551866543)) (lf 8389501029) (lf 3383707)) (node (node (lf 1351717) (lf 936838889090973732) (lf 1351717) (lf 1351717)) (node (lf 13893197963) (lf 936853186164686910) (lf 13893197963) (lf 13893197963)) (lf 7986798679) (lf 1026922978548154426)) (node (node (lf 1062946280693907620) (lf 96767089967116) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311441649815) (lf 7674701308757696561188) (lf 119311441649815) (lf 119311441649815)) (lf 3227907) (lf 136350046027806))) (node (node (node (lf 598041) (lf 1015862) (lf 598041) (lf 598041)) (node (lf 136901614280873) (lf 8560081961807954444302) (lf 136901614280873) (lf 136901614280873)) (node (lf 62129454243941) (lf 1153030369411907652) (lf 62129454243941) (lf 62129454243941)) (lf 3359067)) (node (node (lf 963853893275631750) (lf 16643981424) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094042145) (lf 114354578489364) (lf 4094042145) (lf 4094042145)) (lf 8523735087) (lf 837764097616855084)) (node (node (lf 783718705347707014) (lf 101161714024504) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 122609573945547) (lf 882795691481792544) (lf 122609573945547) (lf 122609573945547)) (lf 141303956299993) (lf 14362386518)) (node (node (lf 97318524510351) (lf 792724797103849484) (lf 97318524510351) (lf 97318524510351)) (node (lf 16711885015) (lf 7969885243834116915238) (lf 16711885015) (lf 16711885015)) (lf 3211535) (lf 11543347244))) (node (node (node (lf 1400971) (lf 139650460008506) (lf 1400971) (lf 1400971)) (node (lf 12550824107) (lf 8560172033800502018062) (lf 12550824107) (lf 12550824107)) (lf 136355080093864) (lf 3539303)) (node (node (lf 1532063) (lf 1022424877082640398) (lf 1532063) (lf 1532063)) (node (lf 11953940561512800755716) (lf 101165136543776) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 974947) (lf 95666572230702)) (node (node (lf 11342766245) (lf 936853182742134846) (lf 11342766245) (lf 11342766245)) (node (lf 62127843434573) (lf 936849882931986464) (lf 62127843434573) (lf 62127843434573)) (lf 1007707) (lf 16644104312)) (node (node (lf 62125695688749) (lf 972886377069330444) (lf 62125695688749) (lf 62125695688749)) (node (lf 69825364418639) (lf 140749300006960) (lf 69825364418639) (lf 69825364418639)) (lf 3260709) (lf 1144009971319881774))))) (node (node (node (node (node (lf 548869) (lf 117659421818926) (lf 548869) (lf 548869)) (node (lf 97318524526737) (lf 140752387293196) (lf 97318524526737) (lf 97318524526737)) (node (lf 140202699579599) (lf 8560172052492199690288) (lf 140202699579599) (lf 140202699579599)) (lf 3457325)) (node (node (lf 1171471) (lf 13825065036) (lf 1171471) (lf 1171471)) (node (lf 68723570860085) (lf 7969930266636251168782) (lf 68723570860085) (lf 68723570860085)) (lf 892971) (lf 3457387)) (node (node (lf 102265185779850) (lf 16844587028) (lf 102265185779850) (lf 102265185779850)) (node (lf 98530627489893313900199942) (lf 127553416003616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 679987) (lf 98964972601396)) (node (node (lf 12416524453) (lf 1044959921273897028) (lf 12416524453) (lf 12416524453)) (node (lf 12396576851988690042896) (lf 118753161871392) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 14020088513050675347516) (lf 17046741118))) (node (node (node (lf 1597575) (lf 98963563315252) (lf 1597575) (lf 1597575)) (node (lf 837768498751226002) (lf 936831195395260430) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 57731139018789) (lf 7674728341350577111096) (lf 57731139018789) (lf 57731139018789)) (lf 3408193)) (node (node (lf 2214731791) (lf 125358150811726) (lf 2214731791) (lf 2214731791)) (node (lf 8523341871) (lf 122055857782804) (lf 8523341871) (lf 8523341871)) (lf 1958059) (lf 3473785)) (node (node (lf 122606218043535) (lf 15234203680) (lf 122606218043535) (lf 122606218043535)) (node (lf 5436416069) (lf 855785094336987192) (lf 5436416069) (lf 5436416069)) (lf 8389566565) (lf 1105974)) (node (node (lf 12550758539) (lf 2147647500) (lf 12550758539) (lf 12550758539)) (node (lf 1728709) (lf 140752387293216) (lf 1728709) (lf 1728709)) (lf 9445881521099734106334) (lf 9371756724247253647390))) (node (node (node (lf 319495) (lf 8322121782) (lf 319495) (lf 319495)) (node (lf 93696104730989123407855654) (lf 7969732108252646506510) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 131407277777095) (lf 140751984590908) (lf 131407277777095) (lf 131407277777095)) (lf 3244369)) (node (node (lf 12013723795) (lf 1015898) (lf 12013723795) (lf 12013723795)) (node (lf 139650796044446) (lf 96761050169364) (lf 139650796044446) (lf 139650796044446)) (lf 15906676909) (lf 1089543)) (node (node (lf 125906229436579) (lf 140752723427366) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124497688531386380) (lf 999913476552638544) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16712130775) (lf 622599)) (node (node (lf 26941189349415) (lf 127553416003596) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804116066455) (lf 8191291207615796346916) (lf 135804116066455) (lf 135804116066455)) (lf 3383707) (lf 783720901484331052))) (node (node (node (lf 1384583) (lf 113262180548666) (lf 1384583) (lf 1384583)) (node (lf 1116994424494424216) (lf 1153022669206519822) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66528037642341) (lf 7969930297422576746566) (lf 66528037642341) (lf 66528037642341)) (lf 3539291)) (node (node (lf 3825410069) (lf 17046683772) (lf 3825410069) (lf 3825410069)) (node (lf 1597507) (lf 140750642249748) (lf 1597507) (lf 1597507)) (lf 17114718415) (lf 94566926385196)) (node (node (lf 1384489) (lf 124807320944700) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 1044926379994693664) (lf 113813078204559) (lf 113813078204559)) (lf 141303956185305) (lf 737287)) (node (node (lf 131404458762415) (lf 936845484885409804) (lf 131404458762415) (lf 131404458762415)) (node (lf 1558312547588464722) (lf 1153049059096592422) (lf 1558312547588464722) (lf 1558312547588464722)) (lf 3195157) (lf 11543642156)))) (node (node (node (node (lf 548871) (lf 11677859886) (lf 548871) (lf 548871)) (node (lf 97318457409680) (lf 792711602964168718) (lf 97318457409680) (lf 97318457409680)) (node (lf 139652943757518) (lf 1153035865627951152) (lf 139652943757518) (lf 139652943757518)) (lf 3424567)) (node (node (lf 81605370723237347941498886) (lf 737356) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8389107757) (lf 1153040261392826382) (lf 8389107757) (lf 8389107757)) (lf 811083) (lf 3441009)) (node (node (lf 52231030448159) (lf 15234203668) (lf 52231030448159) (lf 52231030448159)) (node (lf 118211393151171) (lf 1044925283570614308) (lf 118211393151171) (lf 118211393151171)) (lf 2023635) (lf 12080701492)) (node (node (lf 15637881001) (lf 140751447810128) (lf 15637881001) (lf 15637881001)) (node (lf 14027440272) (lf 936853181466918944) (lf 14027440272) (lf 14027440272)) (lf 2089087) (lf 1144039658604183652))) (node (node (node (lf 1335443) (lf 98964368736308) (lf 1335443) (lf 1335443)) (node (lf 31339638464533) (lf 738668406630514702) (lf 31339638464533) (lf 31339638464533)) (node (lf 130307766132901) (lf 1153049060304551992) (lf 130307766132901) (lf 130307766132901)) (lf 3195205)) (node (node (lf 3288473613) (lf 13825441870) (lf 3288473613) (lf 3288473613)) (node (lf 69823216705591) (lf 104457765650452) (lf 69823216705591) (lf 69823216705591)) (lf 1663147) (lf 3391869)) (node (node (lf 1297054836638023696) (lf 17181728800) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 7047094345) (lf 999900282413105208) (lf 7047094345) (lf 7047094345)) (lf 8523817079) (lf 136348368306230)) (node (node (lf 33538393350157) (lf 4026695692) (lf 33538393350157) (lf 33538393350157)) (node (lf 48934106587207) (lf 6789194542823244169252) (lf 48934106587207) (lf 48934106587207)) (lf 9408965512754617893054) (lf 837756399626174494))) (node (node (node (lf 1368199) (lf 117656066375734) (lf 1368199) (lf 1368199)) (node (lf 3825655861) (lf 1153012773601722382) (lf 3825655861) (lf 3825655861)) (node (lf 135805189808295) (lf 7969930293024530235454) (lf 135805189808295) (lf 135805189808295)) (lf 3473751)) (node (node (lf 1243006692703223812) (lf 15301738596) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 4228358193) (lf 1044931877552914452) (lf 4228358193) (lf 4228358193)) (lf 8523751535) (lf 10604290078)) (node (node (lf 8412490009117514285188) (lf 124806381404208) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 52232238784527) (lf 1044953870872936536) (lf 52232238784527) (lf 52232238784527)) (lf 2039929) (lf 136348368306252)) (node (node (lf 34637904994319) (lf 107756703186956) (lf 34637904994319) (lf 34637904994319)) (node (lf 9076798001593970114710) (lf 7969786164642314584102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260681) (lf 810742499248603180))) (node (node (node (lf 1253521) (lf 102262098313274) (lf 1253521) (lf 1253521)) (node (lf 34638710399019) (lf 999877188910546958) (lf 34638710399019) (lf 34638710399019)) (node (lf 108807751456828358694338600) (lf 1153049061244076102) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424613)) (node (node (lf 5973155865) (lf 15233974284) (lf 5973155865) (lf 5973155865)) (node (lf 13624729795) (lf 1044949469739221012) (lf 13624729795) (lf 13624729795)) (lf 13577312605488510992464) (lf 837765197128482862)) (node (node (lf 7046766631) (lf 114355853721660) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092566125297862) (lf 882802288551657504) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1153058410315186392) (lf 15301910628)) (node (node (lf 8781505959783715651750) (lf 101159096745996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1826911) (lf 7674674293757002055728) (lf 1826911) (lf 1826911)) (lf 3408159) (lf 94566322405420)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95665834033198) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691421747) (lf 891790796242714638) (lf 3691421747) (lf 3691421747)) (node (lf 843875) (lf 1153043562209460272) (lf 843875) (lf 843875)) (lf 3391803)) (node (node (lf 113811198828687) (lf 1015884) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228341815) (lf 90170020102164) (lf 4228341815) (lf 4228341815)) (lf 1958125) (lf 3359091)) (node (node (lf 1288081174635470862) (lf 17181925396) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 963883583311200390) (lf 855780696290476080) (lf 963883583311200390) (lf 963883583311200390)) (lf 2056371) (lf 98964972994612)) (node (node (lf 3959808043) (lf 140753059471464) (lf 3959808043) (lf 3959808043)) (node (lf 6107619411) (lf 999906875724562464) (lf 6107619411) (lf 6107619411)) (lf 14093884496544365527102) (lf 8926494832))) (node (node (node (lf 1089541) (lf 136351522422836) (lf 1089541) (lf 1089541)) (node (lf 93091568025198314593337364) (lf 78069352366094) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707908163813707907236) (lf 1044939574134423612) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3162439)) (node (node (lf 5436219409) (lf 14362214486) (lf 5436219409) (lf 5436219409)) (node (lf 69823216672815) (lf 936838887815544852) (lf 69823216672815) (lf 69823216672815)) (lf 8389533805) (lf 3506557)) (node (node (lf 11476983971) (lf 90166597746724) (lf 11476983971) (lf 11476983971)) (node (lf 6107537483) (lf 114359276273724) (lf 6107537483) (lf 6107537483)) (lf 8523800679) (lf 102263641817146)) (node (node (lf 130304007577765) (lf 17180033036) (lf 130304007577765) (lf 130304007577765)) (node (lf 12618104422856248672326) (lf 1153018272636338212) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17249059064) (lf 117658348077086))) (node (node (node (lf 598023) (lf 15435874358) (lf 598023) (lf 598023)) (node (lf 3825639465) (lf 7231916388498450808846) (lf 3825639465) (lf 3825639465)) (node (lf 9076843046387410583718) (lf 1153049060707205182) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277145)) (node (node (lf 118208171532435) (lf 15435956326) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228259873) (lf 1044936275599491092) (lf 4228259873) (lf 4228259873)) (lf 7449927759) (lf 1144001175697211422)) (node (node (lf 88859811084653856798556166) (lf 140749300326448) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 140753058840680) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13872496543863466164280) (lf 13825515598)) (node (node (lf 91277957943850287122169870) (lf 936838887815544844) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1549304248486510616) (lf 7305766428382346068006) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3260685) (lf 102266124582956))) (node (node (node (lf 1138699) (lf 12483166266) (lf 1138699) (lf 1138699)) (node (lf 11585104751532957909034) (lf 7674728318260832927758) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 136355080093924) (lf 3424615)) (node (node (lf 118759605084310) (lf 17181925388) (lf 118759605084310) (lf 118759605084310)) (node (lf 1613893) (lf 140753058463764) (lf 1613893) (lf 1613893)) (lf 958563) (lf 1026916381478387758)) (node (node (lf 3825606697) (lf 17181728828) (lf 3825606697) (lf 3825606697)) (node (lf 8781650092566125265038) (lf 140749299908640) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1153058409375531192) (lf 917511)) (node (node (lf 8781505959233624260750) (lf 17180360716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 69825364451407) (lf 855780690384879664) (lf 69825364451407) (lf 69825364451407)) (lf 3244321) (lf 810743598760230958)))) (node (node (node (node (lf 1597573) (lf 102266661453876) (lf 1597573) (lf 1597573)) (node (lf 12148170915) (lf 82472901804046) (lf 12148170915) (lf 12148170915)) (node (lf 1892579) (lf 999900278654730296) (lf 1892579) (lf 1892579)) (lf 3522875)) (node (node (lf 7600842271574581174406) (lf 117661569302606) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4228309039) (lf 107762206408724) (lf 4228309039) (lf 4228309039)) (lf 1941675) (lf 3375481)) (node (node (lf 12819095695) (lf 124807724318788) (lf 12819095695) (lf 12819095695)) (node (lf 4899528773) (lf 999895884366594096) (lf 4899528773) (lf 4899528773)) (lf 1126035161941164210) (lf 8926101558)) (node (node (lf 11611234443) (lf 78067473170444) (lf 11611234443) (lf 11611234443)) (node (lf 14430134467) (lf 1044949469739221024) (lf 14430134467) (lf 14430134467)) (lf 141304358887615) (lf 774706005648179230))) (node (node (node (lf 565253) (lf 102259682132022) (lf 565253) (lf 565253)) (node (lf 101167217918116) (lf 1044913185855111182) (lf 101167217918116) (lf 101167217918116)) (node (lf 57731273252903) (lf 972891874627551292) (lf 57731273252903) (lf 57731273252903)) (lf 3457357)) (node (node (lf 114361021636750) (lf 15301640282) (lf 114361021636750) (lf 114361021636750)) (node (lf 140200551866527) (lf 828753594659684372) (lf 140200551866527) (lf 140200551866527)) (lf 7315693613) (lf 3408255)) (node (node (lf 55528894341157) (lf 936838890701586468) (lf 55528894341157) (lf 55528894341157)) (node (lf 113263322349706) (lf 140750240268350) (lf 113263322349706) (lf 113263322349706)) (lf 7986798647) (lf 1035930177802911802)) (node (node (lf 129754184655018) (lf 101165136543756) (lf 129754184655018) (lf 129754184655018)) (node (lf 135804250415255) (lf 7674728330355460833316) (lf 135804250415255) (lf 135804250415255)) (lf 3260675) (lf 10604216350))) (node (node (node (lf 598057) (lf 17046683702) (lf 598057) (lf 598057)) (node (lf 136901614280857) (lf 1153018271159943182) (lf 136901614280857) (lf 136901614280857)) (node (lf 66527500755045) (lf 8191291225207982391364) (lf 66527500755045) (lf 66527500755045)) (lf 3391835)) (node (node (lf 963857191877664902) (lf 1015920) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3825606689) (lf 122052099407892) (lf 3825606689) (lf 3825606689)) (lf 7449731119) (lf 94566926090284)) (node (node (lf 8486285992611741450374) (lf 124806918275128) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 122609573945543) (lf 936838887815544864) (lf 122609573945543) (lf 122609573945543)) (lf 141303956299961) (lf 14362402902)) (node (node (lf 105015240155303) (lf 936839987327189004) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564384921) (lf 1153030367398641702) (lf 14564384921) (lf 14564384921)) (lf 3244303) (lf 113261241024556))) (node (node (node (lf 1663115) (lf 102262903799866) (lf 1663115) (lf 1663115)) (node (lf 1126004372998078634) (lf 1153029266276384782) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 136355080077480) (lf 3260777)) (node (node (lf 1532051) (lf 936826794463068174) (lf 1532051) (lf 1532051)) (node (lf 15369543875) (lf 10066821152) (lf 15369543875) (lf 15369543875)) (lf 974931) (lf 1116988374025961518)) (node (node (lf 11879653543) (lf 140752723623998) (lf 11879653543) (lf 11879653543)) (node (lf 62127843434569) (lf 1044936275599491104) (lf 62127843434569) (lf 62127843434569)) (lf 1007675) (lf 1015813)) (node (node (lf 7583703087) (lf 972891874627551244) (lf 7583703087) (lf 7583703087)) (node (lf 52232641437727) (lf 7674701315354766327856) (lf 52232641437727) (lf 52232641437727)) (lf 3309861) (lf 102266258800686))))) (node (node (node (node (node (lf 90119) (lf 11677679662) (lf 90119) (lf 90119)) (node (lf 797232803100295312) (lf 140753058463756) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609976598687) (lf 1153029268558086192) (lf 122609976598687) (lf 122609976598687)) (lf 3457327)) (node (node (lf 43433863667727) (lf 113257214492748) (lf 43433863667727) (lf 43433863667727)) (node (lf 68723570860077) (lf 8560226076996030562318) (lf 68723570860077) (lf 68723570860077)) (lf 909411) (lf 3285391)) (node (node (lf 1302559) (lf 124805575901204) (lf 1302559) (lf 1302559)) (node (lf 98531217821732469624815622) (lf 17181098016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 111830139851395718072385586) (lf 12080021509)) (node (node (lf 15637749925) (lf 140752723673156) (lf 15637749925) (lf 15637749925)) (node (lf 12396716465226540187664) (lf 122052099407904) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1711436586065756220) (lf 17046757502))) (node (node (node (lf 1204363) (lf 113261777895476) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 972859992414289934) (lf 1482805) (lf 1482805)) (node (lf 107598678076773038304280644) (lf 1153029269094957112) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473729)) (node (node (lf 3288473615) (lf 126457662455886) (lf 3288473615) (lf 3288473615)) (node (lf 8523341855) (lf 127553416003604) (lf 8523341855) (lf 8523341855)) (lf 1859787) (lf 3187075)) (node (node (lf 122608365592727) (lf 124807723647008) (lf 122608365592727) (lf 122608365592727)) (node (lf 5973286981) (lf 882806692101259320) (lf 5973286981) (lf 5973286981)) (lf 8389566517) (lf 126452897726518)) (node (node (lf 1417261) (lf 90162369560588) (lf 1417261) (lf 1417261)) (node (lf 1777861) (lf 140753058463776) (lf 1777861) (lf 1777861)) (lf 9445881521099734106302) (lf 86866519310366))) (node (node (node (lf 581639) (lf 13825065014) (lf 581639) (lf 581639)) (node (lf 11437512784544570728498) (lf 1153011674090078222) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 131407277777063) (lf 140752387293244) (lf 131407277777063) (lf 131407277777063)) (lf 3260753)) (node (node (lf 14161207443) (lf 17046683738) (lf 14161207443) (lf 14161207443)) (node (lf 1144019321196232862) (lf 882802288551657492) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 15906668716) (lf 810734803405406238)) (node (node (lf 99517413531813) (lf 140754334040102) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695823) (lf 1044949472826425424) (lf 1695823) (lf 1695823)) (lf 17114783975) (lf 1105996)) (node (node (lf 26941189349391) (lf 90162369658892) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076798002144061571270) (lf 1153035864822644772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178761) (lf 9371729710346070769708))) (node (node (node (lf 1187973) (lf 117660227125306) (lf 1187973) (lf 1187973)) (node (lf 136351858360472) (lf 855761998687207438) (lf 136351858360472) (lf 136351858360472)) (node (lf 62129454227529) (lf 8191291226307494019142) (lf 62129454227529) (lf 62129454227529)) (lf 3162463)) (node (node (lf 5972893717) (lf 9150621013826612281444) (lf 5972893717) (lf 5972893717)) (node (lf 4765294659) (lf 936857579513495572) (lf 4765294659) (lf 4765294659)) (lf 17114718383) (lf 94566926483500)) (node (node (lf 2751782949) (lf 107758783856700) (lf 2751782949) (lf 2751782949)) (node (lf 122609439694991) (lf 828759092217905184) (lf 122609439694991) (lf 122609439694991)) (lf 141303956185273) (lf 1106010)) (node (node (lf 131403519221903) (lf 972874282441244684) (lf 131403519221903) (lf 131403519221903)) (node (lf 1558312547588464714) (lf 828759092486406192) (lf 1558312547588464714) (lf 1558312547588464714)) (lf 3227925) (lf 136350985551916)))) (node (node (node (node (lf 155659) (lf 136351119769646) (lf 155659) (lf 155659)) (node (lf 97318457376912) (lf 828740400520003598) (lf 97318457376912) (lf 97318457376912)) (node (lf 122609909481630) (lf 8191327243009885143088) (lf 122609909481630) (lf 122609909481630)) (lf 3473719)) (node (node (lf 81605370723245044590043142) (lf 15301640268) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 68723570810925) (lf 1153043559927758862) (lf 68723570810925) (lf 68723570810925)) (lf 811051) (lf 3457393)) (node (node (lf 52231030431759) (lf 124807723646996) (lf 52231030431759) (lf 52231030431759)) (node (lf 127007486173379) (lf 140748629655590) (lf 127007486173379) (lf 127007486173379)) (lf 2023603) (lf 1026919677798285319)) (node (node (lf 1400875) (lf 140752723771472) (lf 1400875) (lf 1400875)) (node (lf 14027440272) (lf 140750239547424) (lf 14027440272) (lf 14027440272)) (lf 14093884496544902529118) (lf 126452763590758))) (node (node (node (lf 1597587) (lf 125356405981236) (lf 1597587) (lf 1597587)) (node (lf 33538661720085) (lf 747675606019473422) (lf 33538661720085) (lf 33538661720085)) (node (lf 128108474179749) (lf 936853181466918972) (lf 128108474179749) (lf 128108474179749)) (lf 3227973)) (node (node (lf 5435957261) (lf 139651802185806) (lf 5435957261) (lf 5435957261)) (node (lf 34638576082975) (lf 114354578259988) (lf 34638576082975) (lf 34638576082975)) (lf 9224444023323630321834) (lf 3416479)) (node (node (lf 2617548835) (lf 17181925408) (lf 2617548835) (lf 2617548835)) (node (lf 7047159881) (lf 1044936278686892088) (lf 7047159881) (lf 7047159881)) (lf 8121147495) (lf 136347495350279)) (node (node (lf 33538124849165) (lf 107756703088652) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232775721031) (lf 792723698397610020) (lf 52232775721031) (lf 52232775721031)) (lf 17249059064) (lf 837756400431480862))) (node (node (node (lf 1630343) (lf 737334) (lf 1630343) (lf 1630343)) (node (lf 66524279136309) (lf 6789194530728616263694) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076870068535266394310) (lf 8560226103384309628990) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178841)) (node (node (lf 10182836929063844724740) (lf 136354743648356) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4228358177) (lf 140749299908628) (lf 4228358177) (lf 4228358177)) (lf 7584211023) (lf 1035914784774340638)) (node (node (lf 8412526037914533249156) (lf 1022424879364341808) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 52232104501263) (lf 140751985098840) (lf 52232104501263) (lf 52232104501263)) (lf 66528305946681) (lf 136348502523980)) (node (node (lf 34637770743823) (lf 114354578259980) (lf 34637770743823) (lf 34637770743823)) (node (lf 1777753) (lf 8560081975002093977638) (lf 1777753) (lf 1777753)) (lf 3326217) (lf 9371756731943835041836))) (node (node (node (lf 1384593) (lf 102262903619642) (lf 1384593) (lf 1384593)) (node (lf 94905178124558541550665770) (lf 140747018305550) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904835916005) (lf 1153040265822011472) (lf 136904835916005) (lf 136904835916005)) (lf 3457381)) (node (node (lf 12416393367) (lf 6644269068) (lf 12416393367) (lf 12416393367)) (node (lf 14161600707) (lf 140751447654420) (lf 14161600707) (lf 14161600707)) (lf 13577312605488510992432) (lf 95666437718062)) (node (node (lf 3288670245) (lf 118753900298300) (lf 3288670245) (lf 3288670245)) (node (lf 8191291231262545068174) (lf 936845484885409824) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1153058410315186360) (lf 15436128358)) (node (node (lf 8781442908838841073806) (lf 936849882931986444) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232909938767) (lf 8191183127821809025072) (lf 52232909938767) (lf 52232909938767)) (lf 3522847) (lf 1144008871808729132)))) (node (node (node (node (lf 1138821) (lf 1144009971320356910) (lf 1138821) (lf 1138821)) (node (lf 3959857203) (lf 936826793187508238) (lf 3959857203) (lf 3959857203)) (node (lf 811075) (lf 1153049059767681072) (lf 811075) (lf 811075)) (lf 3440955)) (node (node (lf 6420178585566483398790) (lf 17046683724) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4228341807) (lf 96767089967124) (lf 4228341807) (lf 4228341807)) (lf 1941731) (lf 3391859)) (node (node (lf 10671546511) (lf 124806919012408) (lf 10671546511) (lf 10671546511)) (node (lf 1035941177349128326) (lf 882802294054748208) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1859795) (lf 1144013270325116980)) (node (node (lf 11745468587) (lf 140754334580840) (lf 11745468587) (lf 11745468587)) (node (lf 1761491) (lf 1044942872669356064) (lf 1761491) (lf 1761491)) (lf 115457101795695841518534718) (lf 139646903238768))) (node (node (node (lf 106501) (lf 12080611380) (lf 106501) (lf 106501)) (node (lf 101716973740197) (lf 882783596853854222) (lf 101716973740197) (lf 101716973740197)) (node (lf 1044961022799544484) (lf 140750239547452) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3211591)) (node (node (lf 11879456911) (lf 136353804124246) (lf 11879456911) (lf 11879456911)) (node (lf 69823216672799) (lf 972867685371379732) (lf 69823216672799) (lf 69823216672799)) (lf 7584194637) (lf 3539325)) (node (node (lf 12013854883) (lf 124805576097828) (lf 12013854883) (lf 12013854883)) (node (lf 6107553867) (lf 122055857782844) (lf 6107553867) (lf 6107553867)) (lf 8523800663) (lf 12483338298)) (node (node (lf 96768634470564) (lf 10066591756) (lf 96768634470564) (lf 96768634470564)) (node (lf 122610110881991) (lf 8560118002699601379364) (lf 122610110881991) (lf 122610110881991)) (lf 2105592) (lf 10603937822))) (node (node (node (lf 204817) (lf 917558) (lf 204817) (lf 204817)) (node (lf 8120639541) (lf 7674638246268285353998) (lf 8120639541) (lf 8120639541)) (node (lf 9076870067985174806694) (lf 7674737355146901635140) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293529)) (node (node (lf 711652314142883974) (lf 15436054630) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4094107697) (lf 140749836845076) (lf 4094107697) (lf 4094107697)) (lf 7449927727) (lf 783720902088310828)) (node (node (lf 88859811120685952419553286) (lf 140752723509296) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100949364644899552838074382) (lf 747687700647411744) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 13872496543863466033208) (lf 13825064967)) (node (node (lf 91277957943849737030778894) (lf 972867685371379724) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12691900403601495359512) (lf 1153025969352065062) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3326221) (lf 837764096207568940))) (node (node (node (lf 1006739467) (lf 136351925076026) (lf 1006739467) (lf 1006739467)) (node (lf 105015911276715) (lf 7969876223440722624526) (lf 105015911276715) (lf 105015911276715)) (lf 128108541542568) (lf 3457383)) (node (node (lf 1302675) (lf 1022413881966198798) (lf 1302675) (lf 1302675)) (node (lf 11953832472922519257092) (lf 91269531746336) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 958547) (lf 1035923580733145134)) (node (node (lf 7046832169) (lf 17181925436) (lf 7046832169) (lf 7046832169)) (node (lf 8781650092016033906830) (lf 101159096746016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1024123) (lf 1106032)) (node (node (lf 1450033) (lf 140750642249740) (lf 1450033) (lf 1450033)) (node (lf 52232909873183) (lf 882802288551755824) (lf 52232909873183) (lf 52232909873183)) (lf 3277089) (lf 11677384750)))) (node (node (node (node (lf 1138823) (lf 837768495059386420) (lf 1138823) (lf 1138823)) (node (lf 12148170899) (lf 792716007319142414) (lf 12148170899) (lf 12148170899)) (node (lf 1859779) (lf 1044936275599523896) (lf 1859779) (lf 1859779)) (lf 3244349)) (node (node (lf 7600842271574514024582) (lf 13825163342) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4228309023) (lf 108861718052884) (lf 4228309023) (lf 4228309023)) (lf 1958115) (lf 3408249)) (node (node (lf 14966579343) (lf 124806381305888) (lf 14966579343) (lf 14966579343)) (node (lf 5436416071) (lf 1044931880640380976) (lf 5436416071) (lf 5436416071)) (lf 8389599349) (lf 113258757996598)) (node (node (lf 11745452195) (lf 792711602964119564) (lf 11745452195) (lf 11745452195)) (node (lf 14430134419) (lf 140751447654432) (lf 14430134419) (lf 14430134419)) (lf 141304358756543) (lf 95668115193886))) (node (node (node (lf 1351813) (lf 12482723894) (lf 1351813) (lf 1351813)) (node (lf 12148162724) (lf 140747018076174) (lf 12148162724) (lf 12148162724)) (node (lf 108203214782563847118798918) (lf 1044949469739221052) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359055)) (node (node (lf 1204243) (lf 15435874394) (lf 1204243) (lf 1204243)) (node (lf 140200551768223) (lf 936839987327189012) (lf 140200551768223) (lf 140200551768223)) (lf 8389501005) (lf 3441023)) (node (node (lf 88253503491431971867082756) (lf 91266109374502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 42336231399437) (lf 140750642921540) (lf 42336231399437) (lf 42336231399437)) (lf 7986667575) (lf 102263507779642)) (node (node (lf 129753983303844) (lf 104463671476236) (lf 129753983303844) (lf 129753983303844)) (node (lf 118211661586583) (lf 1153029267752779812) (lf 118211661586583) (lf 118211661586583)) (lf 3416479) (lf 139648580960286))) (node (node (node (lf 79791760605869320014184452) (lf 139646433460278) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 101716906541208) (lf 828740400788733966) (lf 101716906541208) (lf 101716906541208)) (node (lf 66528037642343) (lf 8560226106682844512324) (lf 66528037642343) (lf 66528037642343)) (lf 3440987)) (node (node (lf 963857191810515078) (lf 17046683760) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1441185969646010416) (lf 127550328635412) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 17114718439) (lf 94567060308012)) (node (node (lf 1035920284480454790) (lf 1022424879901212728) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131405666967751) (lf 1044925280483049504) (lf 131405666967751) (lf 131405666967751)) (lf 136905775456473) (lf 117656670568534)) (node (node (lf 97318524477583) (lf 828759092217905164) (lf 97318524477583) (lf 97318524477583)) (node (lf 16711884953) (lf 8191291208715307974694) (lf 16711884953) (lf 16711884953)) (lf 3260687) (lf 117659287601196))) (node (node (node (lf 9887652990688889487364) (lf 1144016568390123578) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4094124085) (lf 7674737325460087685134) (lf 4094124085) (lf 4094124085)) (lf 909421) (lf 3309929)) (node (node (lf 1532043) (lf 140752723230734) (lf 1532043) (lf 1532043)) (node (lf 125357547602052) (lf 107762206408736) (lf 125357547602052) (lf 125357547602052)) (lf 974899) (lf 95666438111278)) (node (node (lf 12416524455) (lf 1022425980218163268) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434513) (lf 140749836845088) (lf 62127843434513) (lf 62127843434513)) (lf 2089211) (lf 1089660)) (node (node (lf 62125695672361) (lf 999913472794427404) (lf 62125695672361) (lf 62125695672361)) (node (lf 69825364418591) (lf 1153025970023153712) (lf 69825364418591) (lf 69825364418591)) (lf 3162407) (lf 9371783754641110941742))))) (node (node (node (node (node (lf 155655) (lf 125356003328046) (lf 155655) (lf 155655)) (node (lf 97318457409704) (lf 82472901705742) (lf 97318457409704) (lf 97318457409704)) (node (lf 140202699579551) (lf 7969930285327948841008) (lf 140202699579551) (lf 140202699579551)) (lf 3424565)) (node (node (lf 81604190059559036492267526) (lf 14362001484) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4094074925) (lf 1153035863346249742) (lf 4094074925) (lf 4094074925)) (lf 909387) (lf 3375473)) (node (node (lf 34636831121423) (lf 124806918242324) (lf 34636831121423) (lf 34636831121423)) (node (lf 98531217821735768226848774) (lf 828752501456437284) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2056439) (lf 12080685108)) (node (node (lf 12416589993) (lf 140752723689542) (lf 12416589993) (lf 12416589993)) (node (lf 1712334) (lf 127550328635424) (lf 1712334) (lf 1712334)) (lf 1711436586065690684) (lf 125353251962980))) (node (node (node (lf 1335435) (lf 117659824472116) (lf 1335435) (lf 1335435)) (node (lf 33538930286629) (lf 1044917586452348942) (lf 33538930286629) (lf 33538930286629)) (node (lf 107598678076771388835266596) (lf 1153035866164822072) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522881)) (node (node (lf 5435957263) (lf 13825343566) (lf 5435957263) (lf 5435957263)) (node (lf 34638576148527) (lf 96760244731924) (lf 34638576148527) (lf 34638576148527)) (lf 1859755) (lf 3219847)) (node (node (lf 2214846489) (lf 124808529051680) (lf 2214846489) (lf 2214846489)) (node (lf 7047028805) (lf 936849887629803576) (lf 7047028805) (lf 7047028805)) (lf 7852564533) (lf 8926396470)) (node (node (lf 33538393350181) (lf 96760244633612) (lf 33538393350181) (lf 33538393350181)) (node (lf 14497235140) (lf 7674593222366639472676) (lf 14497235140) (lf 14497235140)) (lf 9445881521099733975230) (lf 10603642910))) (node (node (node (lf 1171591) (lf 113258019799094) (lf 1171591) (lf 1171591)) (node (lf 11437512784544503578662) (lf 6494001589552452780046) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135805324288167) (lf 140753058463804) (lf 135805324288167) (lf 135805324288167)) (lf 3408215)) (node (node (lf 1466515) (lf 139646433460314) (lf 1466515) (lf 1466515)) (node (lf 139650795946142) (lf 936845484885409812) (lf 139650795946142) (lf 139650795946142)) (lf 1957999) (lf 86870478733342)) (node (node (lf 125906229502117) (lf 1022418282294476848) (lf 125906229502117) (lf 125906229502117)) (node (lf 52232238784583) (lf 140751448227920) (lf 52232238784583) (lf 52232238784583)) (lf 17114783959) (lf 125353251864652)) (node (node (lf 34637904994343) (lf 96760244731916) (lf 34637904994343) (lf 34637904994343)) (node (lf 9076798002144061571222) (lf 6789194543922755797030) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211529) (lf 6862999537914772619308))) (node (node (node (lf 1253509) (lf 963872582355566650) (lf 1253509) (lf 1253509)) (node (lf 1116994424494424216) (lf 882783596854083598) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 62129454227497) (lf 1153035867104346182) (lf 62129454227497) (lf 62129454227497)) (lf 3318163)) (node (node (lf 3825475609) (lf 1144039658134306916) (lf 3825475609) (lf 3825475609)) (node (lf 13356277955) (lf 972886377069330452) (lf 13356277955) (lf 13356277955)) (lf 16040714415) (lf 1144008872278605868)) (node (node (lf 3288670247) (lf 124807723647036) (lf 3288670247) (lf 3288670247)) (node (lf 122609439662223) (lf 96761050169376) (lf 122609439662223) (lf 122609439662223)) (lf 141303956054201) (lf 8926396506)) (node (node (lf 105015105872015) (lf 1044931877552914444) (lf 105015105872015) (lf 105015105872015)) (node (lf 1558312547387064394) (lf 7010591507102250238000) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3277077) (lf 11543740460)))) (node (node (node (node (lf 548875) (lf 11677958190) (lf 548875) (lf 548875)) (node (lf 97318323159184) (lf 78069352267790) (lf 97318323159184) (lf 97318323159184)) (node (lf 139652943757470) (lf 8560262124484747264048) (lf 139652943757470) (lf 139652943757470)) (lf 3522871)) (node (node (lf 96217938927759) (lf 917580) (lf 96217938927759) (lf 96217938927759)) (node (lf 11658900734477227950124) (lf 1153049057485979662) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 614443) (lf 3482023)) (node (node (lf 1288081174635479071) (lf 138003608223764) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 127008023044291) (lf 828759098526203952) (lf 127008023044291) (lf 127008023044291)) (lf 2056419) (lf 1116991672560844852)) (node (node (lf 3154485291) (lf 140754334384208) (lf 3154485291) (lf 3154485291)) (node (lf 1712272) (lf 936856480001851424) (lf 1712272) (lf 1712272)) (lf 14093884496544902529086) (lf 126452897808486))) (node (node (node (lf 1597603) (lf 126455917625396) (lf 1597603) (lf 1597603)) (node (lf 64324987297813) (lf 792711602964267022) (lf 64324987297813) (lf 64324987297813)) (node (lf 1062977070778040516) (lf 972881979022753852) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3260741)) (node (node (lf 3288604689) (lf 14362034262) (lf 3288604689) (lf 3288604689)) (node (lf 69823216705567) (lf 17180131348) (lf 69823216705567) (lf 69823216705567)) (lf 1941613) (lf 3441021)) (node (node (lf 11208532131) (lf 1022413883442593828) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 140749837615160) (lf 1663051) (lf 1663051)) (lf 8121147479) (lf 136348502523958)) (node (node (lf 90673421238059478307651620) (lf 114354578161676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 103367511432038939215151174) (lf 7674638258362913259556) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249059064) (lf 10603823134))) (node (node (node (lf 204807) (lf 8322236470) (lf 204807) (lf 204807)) (node (lf 3825655833) (lf 792711603769704462) (lf 3825655833) (lf 3825655833)) (node (lf 9076870068535266394278) (lf 1153035866567475262) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211609)) (node (node (lf 1243022086067363844) (lf 15301836900) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 4228325425) (lf 882806686598234132) (lf 4228325425) (lf 4228325425)) (lf 7584210991) (lf 86870344990750)) (node (node (lf 1368103) (lf 936845486160740400) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465414) (lf 1044957169407819870) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 66527500640313) (lf 8926494796)) (node (node (lf 34637770711055) (lf 127550328406028) (lf 34637770711055) (lf 34637770711055)) (node (lf 1549304248486510664) (lf 8560118003799113007142) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3195149) (lf 11543167020))) (node (node (node (lf 1384601) (lf 125356808634426) (lf 1384601) (lf 1384601)) (node (lf 11585104751533025091634) (lf 1153025967741452302) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 136904835915945) (lf 1153043564356943952) (lf 136904835915945) (lf 136904835915945)) (lf 3359079)) (node (node (lf 14563877015) (lf 124807723646988) (lf 14563877015) (lf 14563877015)) (node (lf 14161633475) (lf 1044953867785797652) (lf 14161633475) (lf 14161633475)) (lf 13577312605488510795824) (lf 11678031918)) (node (node (lf 3825541157) (lf 122052435230780) (lf 3825541157) (lf 3825541157)) (node (lf 8781587041621250719886) (lf 972874282441244704) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1153058410315055288) (lf 15436144742)) (node (node (lf 8781505959783715651726) (lf 140749836845068) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 69825364451415) (lf 8560118009296671146032) (lf 69825364451415) (lf 69825364451415)) (lf 3178785) (lf 810743595539005486)))) (node (node (node (node (lf 1204357) (lf 12080037940) (lf 1204357) (lf 1204357)) (node (lf 3959873587) (lf 1044913185855012878) (lf 3959873587) (lf 3959873587)) (node (lf 811043) (lf 855785088431390776) (lf 811043) (lf 811043)) (lf 3473723)) (node (node (lf 7600770206283894702214) (lf 125352647884876) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228341791) (lf 101165136543764) (lf 4228341791) (lf 4228341791)) (lf 2056429) (lf 3424627)) (node (node (lf 12819095703) (lf 10067140668) (lf 12819095703) (lf 12819095703)) (node (lf 1035945575395639430) (lf 936845489583292464) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1859763) (lf 1144013270459334708)) (node (node (lf 11611234467) (lf 78066667864076) (lf 11611234467) (lf 11611234467)) (node (lf 1728707) (lf 140750642249760) (lf 1728707) (lf 1728707)) (lf 141304358953151) (lf 139646903238780))) (node (node (node (lf 172037) (lf 139650057355316) (lf 172037) (lf 172037)) (node (lf 101167217918116) (lf 891790796242812942) (lf 101167217918116) (lf 101167217918116)) (node (lf 1062975421309026468) (lf 140750642249788) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3260743)) (node (node (lf 14026940559) (lf 14362312790) (lf 14026940559) (lf 14026940559)) (node (lf 105015911243935) (lf 140748494503956) (lf 105015911243935) (lf 105015911243935)) (lf 7584194605) (lf 3359103)) (node (node (lf 8338730055520019054755) (lf 1022424878559035428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893198019) (lf 17181098044) (lf 13893198019) (lf 13893198019)) (lf 8523800631) (lf 12483354682)) (node (node (lf 1062946280693907620) (lf 90170020102156) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610110881943) (lf 140748494700580) (lf 122610110881943) (lf 122610110881943)) (lf 3162371) (lf 10604118046))) (node (node (node (lf 598033) (lf 16643981366) (lf 598033) (lf 598033)) (node (lf 8120639529) (lf 7969786151448175050766) (lf 8120639529) (lf 8120639529)) (node (lf 1908841) (lf 8191246189211708604484) (lf 1908841) (lf 1908841)) (lf 3342681)) (node (node (lf 7895918115861830975622) (lf 139653412798566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094107681) (lf 107756703416340) (lf 4094107681) (lf 4094107681)) (lf 8523735119) (lf 783720902222528556)) (node (node (lf 127005338427555) (lf 140754334122032) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912858300615) (lf 828752495148040224) (lf 114912858300615) (lf 114912858300615)) (lf 141303956300009) (lf 13825531982)) (node (node (lf 105015240155307) (lf 140748494503948) (lf 105015240155307) (lf 105015240155307)) (node (lf 1549304248486395928) (lf 7674728331454972461094) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3162383) (lf 837764097012875308))) (node (node (node (lf 1171595) (lf 12483264570) (lf 1171595) (lf 1171595)) (node (lf 12819325107) (lf 8191237152325639897102) (lf 12819325107) (lf 12819325107)) (lf 1117020816129425576) (lf 3506535)) (node (node (lf 1302667) (lf 78071969841166) (lf 1302667) (lf 1302667)) (node (lf 11953940559313576148996) (lf 96767089967136) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 958515) (lf 95666438012974)) (node (node (lf 7046897705) (lf 1022424880303865918) (lf 7046897705) (lf 7046897705)) (node (lf 1712209) (lf 855785088431357984) (lf 1712209) (lf 1712209)) (lf 1040507) (lf 16644087928)) (node (node (lf 3288719405) (lf 936857579513495564) (lf 3288719405) (lf 3288719405)) (node (lf 69825364451359) (lf 999895880608219184) (lf 69825364451359) (lf 69825364451359)) (lf 3195173) (lf 95665833558062)))) (node (node (node (node (lf 1204359) (lf 9371783757939645825076) (lf 1204359) (lf 1204359)) (node (lf 12550824099) (lf 828744804338171918) (lf 12550824099) (lf 12550824099)) (node (lf 1859747) (lf 140749836877880) (lf 1859747) (lf 1859747)) (lf 3350935)) (node (node (lf 1187857) (lf 113257214591054) (lf 1187857) (lf 1187857)) (node (lf 8523341879) (lf 114359276273684) (lf 8523341879) (lf 8523341879)) (lf 2056431) (lf 3424633)) (node (node (lf 14966841503) (lf 124806918242336) (lf 14966841503) (lf 14966841503)) (node (lf 5973286983) (lf 140749300744240) (lf 5973286983) (lf 5973286983)) (lf 8121131109) (lf 1089590)) (node (node (lf 12550791339) (lf 936826793187459084) (lf 12550791339) (lf 12550791339)) (node (lf 1777875) (lf 1044953867785797664) (lf 1777875) (lf 1777875)) (lf 140204310257855) (lf 9371729702649489375262))) (node (node (node (lf 1613957) (lf 102262903357494) (lf 1613957) (lf 1613957)) (node (lf 12349513892) (lf 6493992582353198022670) (lf 12349513892) (lf 12349513892)) (node (lf 108203214782563847118798886) (lf 140751447654460) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457359)) (node (node (lf 5570207763) (lf 917594) (lf 5570207763) (lf 5570207763)) (node (lf 105015844126878) (lf 972868784883023892) (lf 105015844126878) (lf 105015844126878)) (lf 8389500973) (lf 3473791)) (node (node (lf 88255274414891845003001860) (lf 1022424878693253158) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388872717) (lf 972886381230227526) (lf 44535388872717) (lf 44535388872717)) (lf 17114800375) (lf 622597)) (node (node (lf 129754184655012) (lf 114359276273676) (lf 129754184655012) (lf 129754184655012)) (node (lf 122609976533143) (lf 7674737337554715590692) (lf 122609976533143) (lf 122609976533143)) (lf 3514795) (lf 95669054717996))) (node (node (node (lf 1187975) (lf 12482871354) (lf 1187975) (lf 1187975)) (node (lf 136351858458792) (lf 7231952417295469838350) (lf 136351858458792) (lf 136351858458792)) (node (lf 62129454243881) (lf 1153035866970128452) (lf 62129454243881) (lf 62129454243881)) (lf 3473755)) (node (node (lf 1253401) (lf 16644014200) (lf 1253401) (lf 1253401)) (node (lf 1441185969646010400) (lf 17180360724) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 16040911055) (lf 11543814188)) (node (node (lf 1035923583082487942) (lf 140752723574840) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912858267791) (lf 140748494503968) (lf 114912858267791) (lf 114912858267791)) (lf 136905775456441) (lf 737285)) (node (node (lf 131403519221927) (lf 96761050169356) (lf 131403519221927) (lf 131403519221927)) (node (lf 136354006220952) (lf 1153035864956862502) (lf 136354006220952) (lf 136354006220952)) (lf 3326223) (lf 11543461932))) (node (node (node (lf 9887797105876965343236) (lf 1116994970491748410) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4094124077) (lf 7969885230639977381902) (lf 4094124077) (lf 4094124077)) (lf 893027) (lf 3359083)) (node (node (lf 12550660243) (lf 140754333843470) (lf 12550660243) (lf 12550660243)) (node (lf 1630279) (lf 114359276273696) (lf 1630279) (lf 1630279)) (lf 811091) (lf 1144009971790233646)) (node (node (lf 15637749927) (lf 1022431477776384068) (lf 15637749927) (lf 15637749927)) (node (lf 62127843418185) (lf 104457765879840) (lf 62127843418185) (lf 62127843418185)) (lf 2056379) (lf 1015815)) (node (node (lf 7583703085) (lf 140751447654412) (lf 7583703085) (lf 7583703085)) (node (lf 69825364353055) (lf 7674728336952530599984) (lf 69825364353055) (lf 69825364353055)) (lf 3211559) (lf 11677564974))))))
set_option maxRecDepth 524288 in
private def p19839 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32aa653c179194d352e0c58c9082b3012c0ac415b8096056a0aec04b02b905860258160862f013418b4315809a0c52189c04d06250c6602683188b4f15f42d345a58afa16922d4c57d0b51168e2be85a28b5715f42d5415f8096057a0a5c03d029504de20f813685e310741784099808e026204ec0470139115620d845481af012406b40d98092036206ec04901b9036e02480da8137011c04d4095808e025204bc047012d035602480d4886310642184435883210d2229c41b08a5114620d8450889f106c227444d883611320a4c03d0291053601e814c85fb00fc17e427b8afe09ea146c575051910ce20c8432886f106421b48c78aea231a652c03d1a95204e01f8ca4834f06ac0d389d68b6f16dc00947eb8fd607ec0ff87c28fd7204c0fb87ea85db0c5c20e82ed0a35356e25381a30342146c1cdc39b073a00c2694c0e5007634a26accb89183e0b6c5fc435789a210fa175c35705d60c5225dc5090ad507b6023804b03d906be25d813b035d355e46183f70f75231e2bc8577118d30a661482db174535562a183d90add354e1ca83a69aa314346a7c56b0ada03c412e4d4d8746146a6a5c063004205326a4c41309aa14ec0a8843e9a8f148c25c85838aea160a6a2c53f19c5180e34786029a8700f448589350456256a6a0c1931a0916162ba858498fb064c63e463f8d1e18fa69fc3ef0b1934f635a85c105b934ee01e8c809a73064413f8d049a6f084c12582429a6b14641d34d338c0a185a645cc8b0a09188664386209a630f641e2466d8d1e19b2697c4d10879172634c85c900b9343e02e8d0f027919ae33586a10d5d175e2eb86a51a5b17bc0954d2b81da01c234ac6ad0d2a14122e5c5cb00b934a669280cb1a4f193c2f1c6a70bc5349619283d69a47348c45683ed1171348e1f783f311350fe6462889d07f222ba690c0ef01a9206610a82171031347e12286bd0c171a843054d1d8a4e1a5e35086970a09194634c86509a3717bc68cc6a50bad345e0958d158ca21a642f94d1385320a7c41f45cf8d4e173a688c3dd0add343e2fb85c68b97172c06586850bcd32d602e8cb50ca5190e32886990c85186e02e85cb0d0a194c1eb43e984e2186c1f44ce38afa1394671461b8c3618a43314d0d8afa151426e85a499ef14f4123466999ee1692324c6a10c91190633486409a1702e40384cc18c52186a33ac68f0ce912462488cc10c2d32fe2bd82ab197d342664386a89a0b15ec1498cbe991f15ec14b8d0504de123c6474d0781720e3a682c29718f118f635c863c998b104c6624d038a6613442c64d01816a025a67fc301087933f6639818704cd33ee65a805c99f30e4c1d845c38996170a67bc50d04f533d6265858c8d071a0c2484cf38a8e168a355c5750a6a16422dec5bd0d5533c61bc84ee999b15e419984bd199933be0cf84ac99b7024c1b845c38af21adc2e18cda8cb315fc0cf82b909ca09ec28685aa8b8719642c685c309e21aa42c04ced8d72196266dc57907ca0f8c2438cda8b2715dc2c94ceb8d561ab43114ce98a6e164235bc5750d6e1aec2e185bd0d52196c1f283e3090213d42c04cdf818203722c7c39719bd082e2bf82bb0b55081e105806d040d0ace26c85770a6e0acc2c7433786720cdc0184ce78aee14cc268858e8883104c2204ce58836137c188854908a9338e15c85a48cff05fc0bc84308cc3170c33f84908b7f16fc330462787e615dc67185810d52170c32c86b70c4d338e1f9833509ae15dc27884f50b1a32141f04ce18d5a196a642cc850cb50bbe03d82ef19bf03240184cdd83fe13b266dc4fb0b19336620e841f006118ee347863a99af0ddc1b84cd589da334e35586ad0d11334663b8686999f0e541e44ccd8d7616f432d86b70b861aa42c084f507c1332e2bb858e9993067c0f74cc78832130c6514cbb99761ada339c6a10ce509861308490998b0c042204cc38922197c660c68f0d0532fe10b826c8b1b15dc2c64cbd8cb232ee35c86a88c0b1a3c3024cb982b213840ae4cb7809605642708632996b1a142e54cb385ce0c520efc04b088a077c0ad4cb1807a05e4097814c995f012c0bd81db02b132b62f186a70be132ae10c827a9953143428c83c496e332a45b2817716e132a60b9817516f52e7e6548b9f06562e62654c32d06522e6a653c12f0295329620c841d05f92e566528b9506462e6a652c32b064e2e3a651c57f033212b264cc19519312d8e007800105e92d565aa8b6302ca2d725aac16b02e22d52650c16702ea2d8a64dc04b1935327e025817d00e1327615f84e50585326e0ae802f062d326627081ec992f01340384c95974a324e2748b9c9923159423c45f78d4e17da319c179009604bc0ae46118d4a18ca2c4c5750c2218642e185bf0d5219841f183e509ea12042c44c8f8a060f9a646cc8d0b121aa42e186110d2609b42468504991b11fc241850504da322e34b86a10c2932262738374990f1ae43084c858b7a1aea641c30b00610b7e12582de9903086411e442f883210ba313c57709ae0cd42c684fb07c117062e08626851b149425f828d0b0531ee13784f718f531fe35d86138d5a184a63ec21504d931ee13884830b051a062bb86590cb6170c2de86a90d76160423e858c84c31ab4340425f84c201bc12f4c798af209c263bc6b90d6d31d625f828b0b0d31ce035806f041d) (ReplayFast.packedGroup 6 0x15762ae851a9c6b03b42b08e3381b238c606280c30a35177e31c85de9b6b11d46da847a84c703b40be82629c5f00d405685ba9c5b10a417e43738aca099a1b6c36d06e538ae26e85aa8c3f0bd42eac61f0ba938a623c806f07bd37360378dcc9c4f08340c381890ae5389627282bd0b51388e0608d2099ab12cc66a4e2181720e3270fc2df19d638762598e1b8a4a0a242c14e19831615a423d4e1787be150428d43a18742146a70ac0730115384e216847a9c230334006807c9c1f0ee406c4e0d80da11d2705c105020538262e8807c818f031c28d4e0786be02dc1c54e0586b60efc1894dfd80ea37f2701c5cf0bb1380610e80309bff01d40454dfd811217642e7807e9bcb332c63f826c99070e6c6f283c501a6320a6fdc1810299335666a8580903b060c0a542318426092c11847cb903a09fc3e547d7850e09f43eb4df98c62154a6c9c3ef1b2537de2c783a69beb0fbc45d4df388fa332a6f8c53d042e1a626f7c0a501462db26f6c0b1014e28ba6f5c329064630026f4c8e108b623426f3c0ed04c921fe145827f10fd37961cd83c69bc7064c0e94de18c621af209ec12d02791f1e145828105121f1a6ddc29d1b7536be1098dae8227044c45f4ddf833e32aa6eec17119f5374610a827d04dd3736035820c910b33ec4424dbb8a7a375a334c2b90cd1221632983d490fb356c13d4861897a161a089c8db0226221442a8dbb10fa21846e648859ba22212089c10510aa044c6edc2b50cf633344474dd78496084c1224dd18b7e37446eb4dbb853a36ea6e8c6c11ba13766495851a9baf375c6ec88548b130a0414b85889bb3236c14e8dbb10e5375e082811311b5375614086929ba70afc2d24dbb850236ea6dec52b1b7937466e688549b9f137c2a483110899373615a867a9b97123c1394dc98a5a1a5a6e3c2ad032609ca6e2c19503dd370e27282b90b5522260a3823c82272374089859d111e12f444486a919da2212444c67d0b021f8c2928dc2910b22241f284031109370e0cc8cab1061370610c8d5b1955044e42a829d02250b7e14482de9b7f137422a411390aa044c206888909c6197430586491166223c29e839307660bfc6e08dbf0a7e33cc46c4dbf99c636fc4054dc18a7a091c27b8ce88227100c2a3888519c60f9433185ed114e202c04281128aab09442aa4dbf829e054422a88d29b7b160465d859090c333344304dbb842e16226dcc4bd111d36de29f85a69b6b150422a4db3828e08fa6d8c147086136be209853b0d2d1ade35b859091130f941f1833307262222442c335066622126d6c5050d512f560a88bd49b5712ac0dd4da9842e09ba2c4c58904dd369e07780da8cd313940cf86689b4b123c1f04da3997a0f926d0c06b071d367e10c82389b3b051c6cdc4c3086d36660cc827a9b2f086428d4d958b7e1b042c84d938a5614743404d918d7616f42c04d8f8972148c2c04d8d833232aa0d1c1a10346163a33fc5410cfd362e2a284dd0b45362625f828b0b051a0634083e10902121c2c08cbb0b19361e63b83e1090e16326c2c4570ad535fe22b82ff089919fe236844d08a6124c270867f1afe05626c1ccbb0b05360626284ac9aff04bc2184d7d842a0a0c6bc4d7b85ce0c4a6bcc5831aef34241374d7582fe11ea6b9c3950a3535c60bf81589adf0bd430f805c9adb01dc04a469d8b7a1a726b5c0c11ad303b406a4d67831611d26b2c18704b90ebe1d786490cb9358e0cf827a9ac335841f2409d80ee02726b0ccbd0b05357e03b8d009abb01dc04b4d2f8a7e168a67fc4bd0b0133ce28e8ce9897a31ec65e8580992318fc32f4c7d89c633ca63dc39318eb0ccc1f046b9831211d2356c33507c11a9e06080d48d4b0ccc1f246a18a7e138c2d1409b816a026a1b6c4a106d91a7e173831687d315ec1f446998aea3232349c57518f51a3e29c8cfe8cd315f4334468d830e32421abc41306ad1a162bd8c7c8d07104c697467d8aea31d233dc57719d109c62bd8270884b1044212443d882610f209fc039027d04f601c813c85eb00ec17a42f780760bda03ec03500f901fe01a807e810300d404040cd806e0332043c041010d022e020808a81130104044408d808202320a9c04302a5033e01b80ce85f300ec17c415580860552065c03701950c160228304860701141814309808a0c22183c045060d16462bb8590887f104c21f45058d721412337c6b90cdd004e34280128c5f1a1431745f98d0a17e22e9c6850ba51916342867a8bbb1a142ee46378d0a1912316c6850c6d16e634c85b88c531a6431646018d3218022f2c6990bc9183e314860e8bdb18a42f646678d1e1a0a332c68f0d1918c6350869e8c0f1a84303461f8c3e18c232bc61f0cad18e630f86388c57199c33e45fb8cce17ea2fec6a70c5516de35285b68b9b1a9433245c78d4a17f2282c6930a0901762e6805c8b8b171c02e45bb8b8a0172009c5bb002516e62dc801289fb0fdc157826f0a0615dc138848f09fa12242ca865b8d761ab432d83e084db15ec13642738af609ca137c57b04dd16062ba85808b0f15d42c345958aee16521f2c57907c90f862bc83e087c715e41f143e78af20f9a213c411084d0bae02682ea9a4301246904d01808e3402679c57d19e5077e0bd81de996f05e465b4cb9809632e233fc4190cfd32ce0268cb299bf012466f4cab8afe)) (q (ReplayFast.packedGroup 6 0xfdc2c985910912121c27d83e89ac30ccc6b04e179c9213b26c1cd831995093612685310aa5320e20d8e1690fb101464144a98afe21f203dc4a900f536462598d909a2b03a468a490780c6241a001c045000539ce0708e729ab715fc6ad42ed809a0bb2721c27d1c85175619185d49d7b12cc75e41f1896607c22b9c57310d13b6e10b8eda9db3137476c4e5f8996397a743c0a71d0d04f60b2813c9cdb02d47364edf81c2032a6fec0a11bf9044e1f5811288a315142284e9183063a42709c1851c253abe0bf8eae98fb151c63e468f89a61a3a6ffc0a11bfd37be0538dee9bdb02cc6f643578a660d5a341c5330d0538f60bc8e3c80a701040294e2b8a8a38aa65bc12f196d329e01e8ca69dbb139c04981f29db70644155826c9db315146b8407b818e01ec0814ed784fa07ec7214d3d851207ec69e8e1c9b23364472f4ec9843a3b22721c2951c8639fa6f2c47d09063792228c4071c550f4e2708450879f0f3c02c83d28bab02b419f82f90baa020276ac4e71ad93b4e217814a9da302dc1b08d5d823a3572767c4e706dd18a60c38dcd04c90bd601d86290b92002c17a4ecd816a35b2765c4a309560dd2685c1891a15110e03d807909590d76221835d06293b2610d80309d8f00bc0a54341897a0ccc1a04d978afe365a762c4e5057a1692761c21b043a0cda651cca31d8303f407d8cd89d7f0cc41a04ebd83fe3624669ccd309dd07c60fd84ec83d307c425181e883a7133c0e94ebb8d76184c6d44eb9896636c2746c0bd019503261898e8d062d031e06480c69d6f01d4050807e9d4b0d1c7524eb580760c8c67d4eb386be0c4a758c63900b937de67d85f50255187e2ac8e30837f0cfc30f8ea8836b06d424d81be8057009400f8017005637da31ac3050c6a0bda757c44902b93ab607883de9d57052464d814c9d5302b419f807e9d4f151c2018e809d4b0c741814ea382fa0972750c0a1067e0d2c6fe4e9f80ea02840444d518a363a5c6a845a989c616a274ec017003e01c274dc13104453a6600a801d00e13a5e11a851a9d1704647454e9585d20bf2749cc73032a3732748c235029911de0c584769d1f0b9c34f83131d1b137c2274e8b876e369a744c42d05f93a1e1a581090111172e01b85ca9d0b046c6b64e83872a0f2a31ac5fd0c693a0627185aa9cff09f414a86849cfb0af40ac4e7b8a3a160a63ec4031b850da62018c7c86c70d8c1b484ac83b307640f284ac9cf3046406d4d15825634541e84e7781ca032c69383d0825b0594096813e9ceb0e541ec83a6800718b467d8003060539ce0958cad019539c61b38d7a9cdb07740ad80270131252e01d832519f5251e4a3894b05b6256a4a3c2d705b2251a498c07719b1241e023805f03e60832482c9051262256c11689069bf70cfc0568080931339b44c18323131104f6116813c926b179c065490b8832107c6fd4905926a242c1138904926b08a411589349cdf08f412f4e6d86560c9c4bf4d0f825a343a30ec5e50c3939ae73585c49c2317242e285d10bc63842735c5e3019d399e05a81e1041939960508cfa9c6b094440b4cb5996a232423188d2996b116c22e88ca9963106c20e83b5062d292e20c841b00c611d24afc92b12be0b6c4aa48fd80de11d2388c4cb0a56332a2b9c3ef10c9014e0298a28889732d41e842638926126c0f7405391fe23f402280431502292c2b984490896014c2b5856d077238d2029c8fd11fe010c5258045150215cc2258e3100a61cb454540538e22108473380431496098c53188fd11fe01145408573089638c42248a8f0872014c028854f08d619143298e6f1ce20362388ce670086292c1318a63008a2a042b98449151e32c45228e650e222a2a732c043149623f447f8045150215cc2258e310e59383e6588e651937130c21745738086292c0228a8111fe23f42b9815d005604d41de8c9b01b11c462a7871104562862396c0ef1c1d15ce0228a8100de15cc54583b9062e00b406c45738086292c0be8a6302fe2a3c73383cd0a9e15cc388824b0e59399e47e88ff008a2a0473583bd0772399c51e4e6b8086292c0228a811cd639b407680ef1936298c54584490a9e2a3a735c225000e013c7368e71143239ac3274e6d8086292c0228a8111fe23f47364e71809e014c07783d7151539be0228a81009e014c1d483b907aa2a2a736c0d9005a38c42258316877b0ef41e1851a9ccf010c5258e6d008a2a0409a815d1cce39bc6f38a629cdf0b6c1688a5b195e29ba736c17b02fa296c16d8a629cd7178c0664c9b80de326a734c17d02b9399e224844b0ad5399609781488343087c0d0827a9ae311546b8844c9cc7156c28d4e6187260f8272fc53719951a3e209868e9cbb32f41f34e5b89c610241054e599b12334c66e4505842614f42824e5796da2e2c1678b789cab03b406d466f8cde1aa2729c6b10cca13aa728c06b01a934fe29a8d3e9c9f130c0dd4e0188c615420cdc19703363802726c29f1995392e10e823c9c93154c318868a9c8f15242264cdd896e3372722c4f709e213d43058649048a0ec412483cd0add390e31082dc9c8307fc16e4e3f88ae07d42764e3d825e056271dc18b04c906de0a384c3036d37e66fc86bc9c7331dc6654dc1843a08e26d8c5250506160a33cc4c31b61183e2bf8dc0848f19e430782469c6f0e1c1c780b706e9) (q (ReplayFast.packedGroup 6 0x34f446c4f3d853634f26c8c891118223646c6829106663cf424a84c311be23342918d8f0d5233b41f383910726365c45a854710ae36444704f3d91be23646c68291043206646cf8f3d119a06ec29188570c52364479f88e09b2b36541f245b9807a08ea066c143194e3e94227404f8bca16e402780cc9f6f101c7dac5b51b15343e0218d0e9b8f15ec6e34fb38b6a0da26e3c3f5066a3ebc30b865f1b8e140c1f04f798af63de27d8cc0508462eca7d1c4cb0a561ac435786a90cca18c463b84ed0aa60b3c3884f979f2e1aa26f0c29f0b21361e3328fa2997733b46c344fd8a563dcc6f084fc8cf70a7c33d45939976164a7d7c1931c813eb61f888b4832f065c1f0464b8c960eca7d5c4cb0b253ea61f88c7a9f0711647c14fa7861a35c27a9c5371ea53e960c2847a9f470b54276466f8cea10f221fc4b3087e19bc2c04fa18cca07c27cfc1fb19e11e6e221879a9f3b01dc0814f9b88121a827ccc3ed19d13e5e63b8f509c9b14dc72643c7872a0f641e34f9586d60dbc049840e9f2714fc2d54f918c7e0d52687c1651a1d3e3e03a80869f1b036c06a85431c613cbe7978d989f170fc46744f598b7e3d627c4c39307da1ab27c3c32506520d027b8c6650c2d066e6ce8f3d11120bec0cd4d099a1234e21f4c39319190abe15783e89e8f10647b84e918a8e3d1a44bc4b3112d04c60988e909e7b130c0a381bc8923064c2488d40993b151479e45a78b4632742d34f85812632227c1c4c909d53dfe2be85470a360f2c65480ef1c6203527bec6131e43064c1364cf1896a33c26bbc2811aee1612700cf210556380438888da8cd719ac2c04f2185023dfa71fc2e705f931fe3098ce118fd380635e860b0556085c298c5311ef9372e33c8e3f036d31fe6e583e08a4312f4790424d8a42093227ec51f1c010fa627e8c7f07d13e0665983a69eff14c428e8f529efb09441224c8b9916185a7a9c21705563d4a727c54909c2113a0d8c1b1036612b2723c1991c9d38e66ce87d2919313847234485842620a223fc8c908fe121471c85809ef712cc2c04dad882236b46c744d78996135c4534d7f866213ac6bf834e9ddb38c406e464b9dda192a6c8c4cb1b213de60c986609eef06540db4f039e221aba645c57b0322122e1988f0282bf05fc0af4273891e122c6458272919315d434a86970d761abc4644f758552085c0cb4f738a5633d2642cc851a7d3dc620d847313253dbe0fc84ec94cb0424532466189b60cc43304e41866a39027b6c5a50b4e138c2064df3894606ea464cdf30b011ece1f787b288c7118c4644e6d82f639b27b5c89311560de446d4f659eca20827b4c1310a353d9e16b8b969ecb20c41bc88249ec7151c28d4f618b6a169a7afc03d04793d76149885a9ea30a8c7a84f5b8a1a16aa7acc6b319fd3d5e1fe88ae9eab3d0c3f181f710153d3e7a7881b051221da7a9cde51b053d4626c8cca9bd337a446b4f4987fa1ed271cce390d512046408887905461fea1ffcf491ea20ffc1fb889c9ea323141fa88ac9e9f0a0413e88349e9b29b40848b889e973d2c41a82870fcd3d2e144828b0f913d263de87b507e61ec2408c299052a2042677c57d09ca33ba7a3c4070b4d374614b8dd08417151c203820a9e8b086479f4f4383fe07ec3df4f4188123a0279fc2b91ac53cf626e844c9e7707ec40a4f318a8e13947984f3983f63ce2798c4071e613ce626784ee9e6f00fc01e84369e6b151c1e24e3584aa38d2799c4e51e630af42d545558a6215526e4c4131b913cbe07c82c69e5b05d46fb4c8d850215d414982170a7a3232795cc87091922161968884891b1234280826c9e530cac2e44f2788561312792c54108993c8e28685709a1334246c44f218662199a720c4db0ccd08ce12582328a5b012c0268454886710cc379443f89921174296843e99d736246758e408d3b1a7470e4433898610ca78fc5d701113c76656812a9e37117429685529e330a8469e4e4185163902788c4131e213afe1bc8ebe84e30a540c982709e2f023c05d4da9852636a278ac3e7091e09c2789c4cd1e252e1e16a82db170d3c4e1bc84ea9df331cc77c4f118a721a5a09bc21b026d3c3e26e8545089d2fde2ce810917ed065e2bd865d0cc61a5c660848d04e504de0cb81369e1b126425581bc9e1700f40da4f098be604aa783c371065e199a44bc4b50962225a3d6c02d02051e6e063810284ff1eb413f879a9e0b0adc6ef420580de01ac1024f038982199a780c18704093bfe16c8a2086770ba419d4efd85ae288659a810914412cae5958af89a6f053c69b4b2b9656042450f4cf1899a33c277dc10914392fb6036806b04c92f9e5f68d6916352dde60b8be705b22dda77cc18704c9205626784ec8fdb150422747c5902a1f143f64ef7809a0c3c018481583fe07dc40a4ef58172083a3e2c1fb0f893bce0f58d0103e53bc66548d2107953bbe05a820e9ddb19d422046ab854a0ff43554cdb89ce336a775c29f1cbd3ba615283f70b21196e69f839307de196a121c6610d0d07460c9821702a2090c0e88ee78c0a1832772c45709d93b8e29b8c77190e332c2448d0483e3133c0f84da38666368c6c74e6f9cde08da09bc141026d37e66fc87109dc3062c23d41af850e07dc0c781ae9c930a040c98d471a1234126c1c2810b061aa464382990a6e34142448d8287d3) (ReplayFast.packedGroup 6 0x23e40b082c780ea01f209ec8ef02aa02542e7841d027a23e403a82c700f910760548924858f069466242a78086360c49f415582aa253449282d912cd058620c841f034a06a440e893682ab249409e88f911de01d404a8d83127e058402181550b9e00dc070850f126e05942e485f3025604146b5891a827b360c49f80950bee0a9c49b88ef027a259a153c047007a24c448d413d835a04f20b0c91912fd02566c180951235055620c841b058e25fa04ac5d902aa25dc04a8161129a0a9c0c387f9020a048449288f911de1e8c7c742a78836107405a80b911f225fc4778dff068a0d246934161854e24fc0b38043006e11dc0b085c488ef106420d8717103d05860708924812b05544bb80ed127e010c01b8419083607040b0894d02ce072447c812101aa009404a809f016e24944bf80e10b8a0b1e1948989130215a423b4161838205544bb8161058e16744c242c7830e24fc01b8509093a106c2d1868d0f3e361c10689831302027c072883882c3070408b82c682ab24fc0aa8161038e23e44a680b5030e0704106415582aa25341698924854f02bc4924155852224fc02180370a121274253841b030e055415385a50b561a343cf89831b0e05ac4c080e50b8a027c48c820d12fe3b440f94155930a061c14880ed127e010c2ff803708361a343cf898304ba361c0b5898101ca171404f891912fe3314106895b1b1a25f421d8155055621c24adc4a70836107474e83151dba035248cc0b112492456058812a91af02d40f08e849073010c0b585c4903f359c4c147a3815223ba3cfc41908361c5c35c89828e2f3644190866b12f91b4e28b82391215143e63781a500f912ee07b8cd882c3106c20f81c1039e058449f42a789760a9c38b891c854f0a9c148849d094e20e440f879f03e6235c287885b09760a7436987a3049624c448a48d7893a129c440c047009607ca40fc2a710b603e428784bb0526207c44082890496256a41cc85b05360a9a3e6c5090832106c35c856c8e2f106c20f817b02b91c560bf815c854f1c5c4b184bb0f9a20e41538d431d810a9e25d82a70f9a1c5476048399232045c16147cd8092246238bc4bb0832143c3e68ca5120a1c5a3e6c50f0f9a1e5c41c827d1d8222023e6c2890f99143e25d82a78a2e08e20e8c53b09aa0a9c0e844bb8976360c65f85090a2e143c20d85b11326328c1ec82ed11ad12ee65f85b1132612ec6514987823e07ca4a1ccfd1325235e4c98943130e10ec46b4d91864e0cb44c04d8781e2159c1324d838836107c7344d27862a25f23e6c71505160a043e64cfd928610ec4c34ce99a4e0f5a662c1871de932fe20c841b1acd1fe60768e9d1ad11e7e3fc829d0f3d328e20c841b1bd131be20c841f18dd1f3624e84a5092a207c38b8ca30f99324628a83a6928f06ec0a543e5866a0f92335c41b083a0ee418b44258cd61092491c4190836383248fc4e912a924764a38923123e0b5448e4c6f8302052a498c0c11261183e7af860e98d30a8c0fd8bfc978b302c5e281a913fd2fde0fb81ff0ded2c861ec856a93b70a042c348df8726364a466cc6f18d20d2454648918a8e0e54448454589ba151429647118a3a12cc265852b119a1c4416482cb1c2d1c46466851d0966132c29587111bf2361c35f48cd896614747d18e7a91831cb41dc802d062522d64ed89ed02fa0562448c049009a0f2a23fc21308fd21d62868ef0901b01d478f47e585b20b4c61a41d599ee3b9c0ea47b981da39e2220c2131e2103360a080cc848f091c2204779848a330416b826e8d030fbc34045af866a3e2464883548b2b149467443398a723312102c2051181024619c809106e9081610288de87cb0fd41f24205850a081444843e38af6160c35886a91e563eba102c20510ea0a0425e83330b5e16fc10288750b2a1ee41f283e707c613d428182911af1165640684bd040a21d427b85250a4620cc46687790fca06442ca826d10af330435a8586901b12f410288750502160c3548c8710ae140c1c988b5080e151c7988f61101a0a447904857897a081443a82810b061aa46438b21116a3cc44068d4110ad2c8610288750b2a37c442b48d99cfe3dc479d4285850a2362470c5231b050a164708857040a21d4140820510ea132c29b82ab19961aec2de8eb91066184c14287e509661afc3328cbf1a8e06346e588cc850b0a1476d48a98556397a2d7c619040a21d445485af0fc922a646f86b311b2081443a82811a8e233475c88330ef31de43bb819a8cfb12cc2c145af9a72215a2cac20510ea0a4c42b4205840a23021f1c8a90a8e3eb2102c20507c623847dc85af0fca23640ff867d10660a1c5f98cfd0b2a305a33ec5af0fca23640ff8fb91e8a081c33e8bf2840b03ec07c83e311c216bc3f282b9040a19f614588de840b1f9440681f70f7219f41028d6d1d9a01ac06a8b10840b2c846b480d5040a35645fb8a4e964336445908bed1e022c426c8cefd0b3a2cda33ec7e5101a07dc5b3820501aa2bea2cac24b10ad121e671820687c70f8c1fb8d9087c73ee42d787e511be19f46768c7707ca0f8c24384fb0b2919f6354867c998b134c6624fb990ae0a746c8c0f90f7134f61f785350d0116be69e8d911066215c12f824b11be16bc1448c1e91530fac1fa8e81115134f62da88df0cd2203442b80f90f720a746c888330496)))) (q (q (ReplayFast.packedGroup 6 0x1a40e286b10cca13ac22b83f2838b12f470d4099802e00f401f8457084610ca00ac01703861bdc1bc84cd0dfa12f4383852500ca06bc1c580150132006400d803d007e01a40ad83150dea07f40e281f1069a2ba45e181cd17b907c600b81c30dee0de426686fd097a1c1c2928065035e0e2c00a8099007a290450a8a49039b08b42c1843b1ca5071600b86fd097a149401e8ae5177e08b42c186b10cca00cc27584230de5070e0e1826700ca005c03481c5041206bc1c5801501321c1c11781f9039a06a40f8899e845f13040c78065002e01a40e2820909b60cc40d7838b0e0e00f44a88ac7175e253c117822d04c2122c34486b109de160c3c941c3838a1b8c0e186e484cf0de43b841f1802e006401e89af13a6278c11581c9116907160e28770839b1e4c25e87070a4a15d426d8065035e0e2c09d8015002e026401e8939148202143678cff0d621aa42908f79039a1cf415d8bb8838b01940d7838b0276005400b8099003200f403483790386071449c893b1482021436881f1177239f45d3820d03922eba0f8c4b50396073467886610d0d07160e2801700ca01a410681fb158d0716383801700ca01a411581c5041a07ec5f541c5838a005c033806500d2083413381fb0066302c3c48565084630220e2c01700ca00fc034820d03f62ffa0e1c4b50e0e15d4292858106f212d426d833100ca06bc1c5813b002a005c04c801900d21ac4354863f0cca13bc2758457038a0d4447d82ff0cc232740e1815b149107161bc84b5002e006403481c5039219840ac8940835f112c09dc13b0f2a1e5c00b86ff0e0e3874358866503e2115c0328069041a00f401f81af086a1e2a0d7c13b002e1bfc3cb8e1d0d62180c01e81af036a1b9a225c01709fa112c0fd86ee89fb112c0fa8017007a2fdc0da86e288b7041c57b444b8efa1c1c14487711c3a1ad42e0844b05ba092c38f444b889614fc1488f41002e1bbc15086ca889701a40338267002e0194106868d0b6a2fc21f9c1591e1d0cf65fc89e9035a2eca160c01717ee07ec36a42a3802e064c0c886d4850b04ec3c141fd8a1e29cc53b834714e104ee09d801700ca00f403481fd041a0a145d941fd83fa1e4c0fd844a827707f43c9844b03f60a140fe87930896005c032803d007e01a410682a3159a0b04389813b045a08ac37282dd006618943c4866509623ec41f942c1802e0194034820d089607f43c98c690b1634ec160413b850a07f43c9844b09b215dc00b8065007e01a40d2818f096e04ec1048789180a27a44a982b30d121d3c19e8260856700f401f8f37086a12bc77242858b1616c20fec017050a07f43548c770dda0acc38d41fd850a1dc425984cb1ef6363c29281fd0d7e199400b803d007e1bb43a38703086a367422b8f6f0db507f601f82850ee23dec28e874b1cea13c40fe42858ee2132c2c5803f08b60a1473a875901d61d8222dc0170dde1dc4295851d1f2e3dea225c0170ddd0ff6109870e87e7132c276420189963372019c03d007e366a00bc71f04020fcc3b58017006600fc73a803d086a11b43ae87490f1a1344075876687e70ff41f9876a87fb005c01e803f0e2e0d5a1f9c03f007a10dc26186de86af132c66e8cd11dd508061008d8f0ef9080600b871f0a6e00cc01f8e750d5231dc3b881fd899616343ac83ef0ec103ae199865a80671d043b08033040a005c07583cd03fa0fcc27e877083fb019c019820501d60f7c1e6851f002e14ac210806903fa1544351869b0cea31dc100876d08f6373a100c0171a06339c341835707d60fdc14882ff029e19bc36541fd88ae116c6e7876c81d7005c01f83330a560e9c1c883950eb20fbc1f085bf0d82164414f871e8067081439a80170b160194019803d007e14ac361876b0e8210dc2d6877d0932130c3b8838f0a3a1b7c2658cd51b1207d40fe82010d5e1aa45e2863118ee0de41bf85510aa63dcc3a980eb08960fac1fe8cdb0d951cd601e803f0e2f115c21a876a802f005c3c1470f8822347200bc70f0eee1c5c28580170e6a0fac79986ca8e6b1df438b83950eb21d8467987408e2f1c3c00b8067007e0e9c1ef8f310d951c3e29f870f1e661df43b083eb007e39d438b80f90e691cae25784b909663cdc3c347178e8212f44ed86a919da31ec3ac470f802e1b2a380c4b30b0d165625e8d60802f005c2ca82050e6a1df438f8217053a14746bb468d8d1a1c3c125872a8d1b094412a87008b2b0ae46b1850d0b6a338a00bc0171e8a1a3429f8dc307d61d843be87070b2a1d02346c03f1cea1d6200bc105002e0054081466f81263b2c76e413d80ea028409e8f8e87e71d841f987528cd7065410746438cde1ac231cc04b008e12ac25081f28bff00d40208e648bef32e46e281588bb30a9414b87fc8a1f143c62d834918ad143e1a6834b18a912ee02e82f319210b96172830288ef0c7467d4425864233ea20ec4a70832125420f8947125d0e2619483830c860f4207ac0f509750a9e2e9807c80bb204c02e41619326247c4c641558a4612e4212413d9c0601f202ec05d1219032e1028419083632d204ac54f04090176492805d12ba0b5c4b3405d930a14541d3892501c200dc09e894d015e106c0aa8d4b130605d4153891b0e2e017431c80ed012a173c0b085e30ace19ac1ef897d0752032c1c48011068a0c0a0b0c0b711de) (ReplayFast.packedGroup 6 0x3ac1ca88b90a7a216c075c20109b21a4c1cf83950a160e4410280eb104e21242928537053e11fa075c8c70a6a03ac22083570a46112c69e848510991106236865a81d703ac29282890b0a34f4357884d088222f2075c829105e03ac41042018d460e541cf8693040a154c26c83a3072208041ab85231b1e1aa463b8f51095e1a0442644af8d5612bc33d83ef0ae6201478287b486af22ec44688511bea33346f04201872a154c2858d9d0b6215ac22b846d0402214c426884101d713440754201853e080445f83570fbd08061f78591199a080444746a38d26081426c839f07460e542858887115e212435188b11b3a1f742d888b31b0a0d5a351c3910a461a0a2a9c5370a6a2122100c39119761a1c265861304021f4436e85528d3714b43c844d9872a0e4428c84d88cb716c42b544d9916e230c44985350d7e0ccc35185bf0d82196c2c884d90522203c6b18d128d271a4c1c88519072a22dc35f869b0d76338435146bf87de230a351c8c318ea224a34dc52b11860fbc69f859109b20a444078d6310ee380442c4693872a1a4c457852b0a321a8c7a888050d36358c14882b71e921642351c51d0d7616f467f888a8d3721a4700884c8d2714741ca839111be1a0c443404f87b20812005c187030606d2004c00b0012001c002804f1c1108de11b821b02b11a4601a80ab19f509b6141826c81af3a9c7a080d68d1b106428d45d78142175c23b46858a6e3554124824484df140c13743e3852a0f8a341c3331cba33fa1f1c28107c5188617086210d0919be71b836a888f111c31942718966161c3548c8704e112e60fc881481eb12e407a461385020a6466586bb0c2616f43494427806a00ec4fa40f58a46109a00ac01501e9198600a8ec08c5b005464b419b802a066a312c0151ded183e00a8ec28c07005476445dd802a342a0d1c015034516e600a887c89530054254439b802a0e6a2d7c0151ab50bbe00a82ee866f005419b458f802a163a2c6c01519b1160600a8c9e806300540184071802a01c20d4c9f303522eda2bbc57d1ec5154e00a81a30a3209ec14886b68a43145428585111dd9056e27284dd02b5147e51481071609013e01b804e88670114219450f8432183a27ec3ed0b5d13ae28c8874898300e468744bf8af23eba225c52308950a8e02282a28123101404841c586f20712257c4b911c110fe28e843e812f02dc04b42e586360b92241c219046d11de0508f8e88b304145f3444b8aea36b221dc5791c8110de14f8ee280f7129403d42f58096241a03fc4b51d7d00667438d1b045d003e19f82f50ba201fc002800f003110ce058847684ff09fc140828b0f310fce1f98b8d1746043451e43f387e631440838a8c87e7042c0848a6e87972e241688c1e84db16f430982151b62120c13643c1802a03f464081410b1d0e2e02680490a860f646674373892612641b7435f820e2bfa1a7c0c11ca235b2160c0ed01aa036c1e08e3085670acc4fd831f13ed0ace18e832913f10aae320869085470c8403342858bba18b4044800f0605099e191803b0162039c2e2422f821204aa104c035014216ea04bc35f012d07f612a80ce83ef02a405889fe81a70e542a18d30812300542738549062211547c2809102ae0cdc1cd80d3079507c601b80351345073626686650c7e0de46bf41c5866213341a741c38a862c820d7c7bd0f4e0aac3d4413b81da3e3204ccf8d1bcd01a608b8d6a80cf00e46ee406586f2218a01fcced190e323a01ec015009234aa00dc3b90e5a00b418b401980760cfc1918d6e802f124c25181bc802b026400a8017007a00fc00c86eb0dd2019437984351b3a006c03386d50df61bdc69c846d0c2e1bd433284c90565019604c801700321bac374877d00ca01a4291820d1a123c2c36a401b8efa006c04c801700321bac1408015007a00fc21b8d9d095e019c15181c31cf5006e04c801700321bac14986e880331df400a803f0032006c0fd80670e4e3674724878680370a543be828103261cac0e185868033005c0328069041a006404c8f0b0db1006604c8019052a0a6c38c40198276005c3be82850132006403481af0e72148c0ac873d099e396422b8f0f003506be09d818f03ee1df414581af0386351c3c341c3802a1aa435a8c870b8209b416e8211049216e20d7c18f0efa0a2c25f8015035e33ac2c182490d5216e4643821104d906be3be828b097e13dc42b8f20827706bc14a813a835f07dc3be828b097e026439e84cf05661a242de858682771df4145813b035e342439341af807a00fc21a84570efa13dc28e8f21040a185c23686750e4e35243c6413b807a00fc21a845703ee1df414584cf0566396434484f71ef9026669d801480cf005c5fb82c10dc5005600a874080672a3c62981cf17c5006e39d84590e7100560d787530386005c37b84cd0e0e1bf42928379002a3af436a4015802e070c37b8379099a1bf425e833100ca06bc1c5813b0e0e006401e8069002a0fac00d81c50d6218fc332834f09d60bfc22b8099193a056c37a843b174d006e09d8707007a00fc0348bbb15c208ac61181cd0036019c686803308e9019e033806906e5006e09d8017007e06bc00c806918ba0fcc00b8019003600fc034815b062a1bd45eb843b18a9073601f859d18bd005609d8015002e070c37b8379099a1bf425e87070032)) (q (ReplayFast.packedGroup 6 0x1c3c1ed809100e20e1c78b470f87be368438783f9081630a2387c50d09c214b4186860f1f291c1e6ac870385b20b545be46fd80461bf42b7850d04711bf637e86ff8a3208e2066c50b0a8a03342c746fd800a0e9c709823e8df7018c17d86028dbf1434296860305ce0bec6ba84548047001436f80228deb110c30146df8aca16d2368c4430b1d1a6621484c4804700141f98005047e08e428c8185043614346e08d9f03ea0e9c21686971d1238fc23a802300521a642d88ed909ba36d4081808f057a17da34cc4751c7e01c42d88ed90c6703cc08181191e65154e2a987fe884b05042c743f38ac616d2052c3a71026146a002c0a5000a1bd464a41ab82ba18cc11e4005800a0d842124183830608f2002c0a5044a00141f98c950dbe13a40ba8aed18da0cb40d543f3800a029437d822507e613a40ba86d103560cb416c8c3a8357038406785e7006e02bc67d8b33137e06ac00443f387e61a62002c0a5084a113c64a80af044a1bf4274817515da27fc61f8c6d01c206ac00246fd884a1b7c227c44f0b61114601588131c61113e07686db00d203041ca8ea701aa0e9c08c8451089d1bee58184e915fd1bd636f84e905b230fa1f9c3f301c216d42a585e90cae0b6461e83d718811bb657f82d916651b4616c8ad88d8304747ce469985b22b72348c04b0dd9114e06780e516990fce06780e516950a8e2d885b50ab615f46a641f18dd62a4c5518a9d140e0a8c2fa822e814b0e1c6d08425044a02941d2838f013e02dc0f8836107e61b44582803701c21b7c06781750bce014c67d832716790fce03487e507e62e3451e8b8913a2072c36043618ace16d20f8c22506b63a2c0f88b0508a600dc07080cf0bce1b7c0ba805319f60a9c1938c5883e316c42b3840307bd0296112836103e20e3c05b80a5015e114c01b80e1019e179c36f817500a633ec1968b4c83e30d84212822500d20e3c04f80b70fca2abc5d2817500a62e245d089d101ca0cb40d58698814b07c40528aae86c30e1c6d08425044a0d842d886910dba1bd40f88a91014b2c0c50d8175008202941968b008deb089405781ff03f60b6477f86f50def038478e80ce8deb283c09e89aa8de704245a746ed8c0600c4097823c8dcb042455146e39f2616d2348c0691d4e1b6a052c6ef019e179c67d8691014a266a1b0c4250dca0e1c1ad8361044a0e3c04f86e302ea16c42ce86f303e21bb455582cb15511bce16c82d316611bb637780cf0dda179c1538a368ddf039458046ed819e179c2f182a700822cfc19685c48dd703a455046e9820e2a62373c32d06422b9a372cda1070e01a473c8ea70b611b8e2d884090b3a100c72a8b0305b20b4c61946d783fe07ec36b46df974a0b6462346d1955e114e16c8ade884b114c36884e9084a2de416c8c188db315f436c442588a610945be82d9183d109611c850d1b82114c2d885b50d9e0e3c05b84250b3a2cac0ff81fb0dbe0b644e4813d14611b7e4f5813d14b910960fa8b7705a60b2c5ba42a7808a1092002c32d019e1a642f38005054d114e16d86d109d2114c4938c93125216d42d8853f0ae20e7c28d821d0d9e2bfa30fc57111d626d430f86ce88a7114c16d82391b82143436f82d517111b7e1c3834501c6089406785e11a3216d4367838f03f60b544da80b71bfe28ca36ec0b7071d1b6e06080d888a70b6c5578903120216d42d8853f0ae20e7c28d821d0d9e2a42226c44d196e114a36cc61f01b11b5608b8cde8da32e1c5bd82d918391b3e2b883dd07b203621bacf7f06ea03741c38b03169e289c7438b448d970efc06e45b381aa036c7c6821d073215dc2d946c3877203bc1ef46c1835604f235fc043008228b2290c5210d7e05d40b38bce8d7f14845e3816b17dd14860b4817702e62f321dec3bd0a411aae0bb8f288d47088427541bf8a920f22008cd29001a00440df460d835a28fa19ec06d04b906a6191800e834f0cf40d381a8848715ec0c984cf04863ce20eac15107f60c040ea43af87260ebc7c444db99da321c6d28c78894b362c686811f057d123e0ca84198832130c25641d5810a136c67b81d50c1a123c7c841ef894a12741b7407980ee01e40f74699806e384234bc42d1d8e3a2209ac04b026a05641018070826310b40988d7283bf04bc0ef842d194e1a5674a81b086270c4c6bd8397074d188614a827d0c4108de71e817f046d0096013802482bb04d40ae469381c6039c54843d786520f5a340c0b500e115ce2b987bd11720fc4462467b8866284a012c0250445196e025817f00e1161673a8e3f01a515ce2b98f570f6915ce1fb87b28aa7202c1bc88008aa306b421187e08a6b150c1e344d990e60196032885e895f2a1c23b89fe890b126c249888087f3348c1fc447f8a4a0a0c7a9444f99663cd2225cebb11511106035825c887b0a74109857907261a543048dd6875714bc33986311b9210f41d58550886f35c42278e3f1c320e9a1c8c15902fa05fc2b64357853e14dc1408217086e3794100c6a913b503ae07588e307220e8c46380eb04021104225889510f2234425e82810822148c1ab86af0d2e085c42d444b912a21e425e828106ae1aa4643844b106e36743f48d3910b5112e1408525042a3d7434c444181d6231444a833311c612f41c884411cba0d5a220c78505120a2c41b83c10fd10d5e2c388e28403) (q (ReplayFast.packedGroup 6 0x2046fd800d00ea0dfc53c85cb02ee297a257c0470d0111ce54887610c3e179c2e98dfb15f910be04f80a7008e01c20a5c14b01e210bc0c5856904c910be0a58361085e0e94002822505f3302c5668b7301c2033c2f3862f0ba627a460a8c0506560cfc5b18ea8829710bc002847307e62b342178005074a11cc1f98225095e08e411f821b030a052c605842101c2033c2f3862f07e627a46028323067e0be2257c3f316e5125e0b48b6088e7367c21783a5000a1c9c24b84af01c2370413389e9182a302c5f8874f1809099e3938497095e089423982668aa3040c08286f684cf02ec13344af958e2b2c4d38ac10ea62b12133c5b50b620f641ee826702c61484025807084cf089407080cf0bce174c2f18267095e3adc2ff837f18120c9c5ff44af91ea1b6450e426793ba278c4ce89e10082099a24bc72716da2dac5ca8b65154e2dc43be89c6885f1cec10784af085e15a45f6442f895e0d8439d820f1dde1c6421789b30ece0d8448983a5073e1e3411a843515be2bcc5718551156d10be1b0809f074a089401b80e1019e179c2f1878b085e1d9c1d2839f0f0510be24b8513085e08f46538995131e251419588388f071e342f08d1906c2081c0e08c73046a3be421a83d90db61e4439a84778f0611da3c8ca7b14da2a3c2a88a448f17027c3b3836111e60e941cf878b0f1b08f4637851a8f1708d402989f5140a27fc4eb81711d691c6625783610e76083c4e887190ecf15845f6471986c224b41d2839f1bb208d421a8ba517122e5c2a88b5e895f1cec107809f1dde081c0e083a5044a367c11c8dc10a26143438c83f3095e2b7c55782d715a912be3b380e1019e178468c84af0eef27cc16b89ee8ecf2df44e88b9d147a038c3acc735019d1c660e087670eb2014c3c480e1019e17842f18d190f1612be3bb84af0e322d1a3c5c9ef13fe27d4502817704cd1e265ca8ba516fa27445cb8b9d02ee1df6071800e8ecf07042da85b107b21b3c3b38a910e1e1dc43be86df152e167477e477d8efa2b443c3c2d715b11df62eb8a0d14221d3c50b477193520b5c4d547678d9e07043b380e1019e178468c87710eee1df45118783820a37fc0848345081a2d0a3bec0e1019e178468c847714c20b5c534477781c2033c2f385d30e6a1bdc082810300e63aa452f82d714cd1dc63b689ed05ae27c23b6c0e1019e178468c86f7020a040c03989990ed73a1c08389c10b3a26f23b3ca1b0c3e1d8439a8afe8ec3033c3aec69315f11cd62f085e71a32174c39a8dfe8eb32abc56a8af315c62bb44d9875381ce1d3e0bb8327001d1d2e4d2817113611d265b98bf905ae2fc23a3c5b10b6a14fc7a047418e8231c41908c668e830cac18e8c6a8e7b033c0728b188e7706040c3823e8e73033c0718b0e8e6b0de475b472b84b215c21bec38106fa220a393c727015202c44f14727938e02b45b6471f866e3222215c42b145e02844e340a78e3e1c9c05680a713351c9e4e680a114711c7e05480b10146267a38dcbeb05a22fea38cc1051c451c5e0028b1e886f2bdc21b8443149a0b445284713960a014c01b80e1019e2cbc5a985e702ee33ec1958b468e231b94503470f81ce2a5a37ecb7314b6304c08484368df7116c37b46e99bde37b452a446388ba118a2d3caf7152a10dc2d3859d08b51b86541847713f51b7e3748a068b4f10dc24fc4431439060e0c1823883b7139476285a30b4a1e6c20681db1d1e0dca239c6f700ee382a21bc0e1019e32b421b445b9df61162221c45b162510de095842b8152028c4ce41a78b4e1b7c20640cd81b22c7a048cec509ca1e6a011c3a7014a38fc37d40058122033412d8023000a0e641ca80d9160a0b6459b408f88160fe45a840058122001406685690abe096c01183a71026023c2be8d4d043a069c1b483db1e6a0f2420380d487b70b9c71f846d0629069e0028091019a157c2b483a71026023c2be8d4d0436365c12d818b004607d40d386df070e0c4c76c847505f60f6c03884730c050f6e0fd86f0834f157c2b483a7102615f474b8d971d8a13940da86990f35023e0118091019a00142af8569074e204c0fa808f1e8606d42168e97028238f46b3849f086d023e2af8569074e204c6cb825b031607d40d38f771ace0bf4296802d005e023c03841a79026365c179845703ea1a5c11e81a70fce05543f0846d05f60574370860301ee01dc16181e8819b0014048818b08f20f6c00280eb09ba146411e80cd088610ac7d244438a2a1444221447380ee02ea1edc0050dfa11cc00280910316008c22b83a71c2611e4770823d04320994030819b094a0f6a239c473000a1bf604880f11c7511ce002809103160e9c40984791dc2138421486fd0a26110c23946fd874e0014709823c8df7127c6da43db87b61faa36fc4e31f36374a239c6df08e61bec23c46df89c21b7a048c6fd0046370404883dd1aaa036459782d5166d1c1e0fa8706811f06540dd84990e1e02ec03b808f02051c3e27080b71b8a32641618eaf023e38da296c4e10a590246002823f030a367c011847901221294002823f030a11ec6d980910fd6115c1edc7c503fe07ec38887c0812308fc002818508f610ac23c82390a2e14342898d9f004613840488ec50f35024601181f50dfa001411f81850472143423c84e10a5a11ec21585170a26367c3cd84430c06) (ReplayFast.packedGroup 6 0x346439a876a83e30704053839507320e5c1128b9f0dde033c2f085e71a32174c0f880c906260acc34883451c2a28e21bac5150366050436842b381920c4c348834500e6022c4cd8ea9146907c63778225193a06ac0ecc6bf03b205120cec49b033a065476941d9960605ac57a41ad825a08f20b2c041143504b604a85b50ab616c40c3821d043208d40968eef11ae1b0400b85aa825b025403381870b6216d42b28519074e113c68382350436086410e854b014e04b454886eb03b205943a58a9f0dd62a841eb82a70c9e041436f85cf0206167403986e500fa283c0d68a0883b308941038159034a19e417e8e3f0052040c08281f1054e2bac55981d915790a9e68b83d683e32bbc55f8ab503b31b9c260416580ce0254683844f025a2a440538a9f00ce1bac2da8519074e152c0b28e3f15420ca41eb89a10ca600d42ff867a82cb070403386eb012a061c2d885b50aca14641d38235043608642ad867905f610c4107849b00be180c07b8165195e1b7c13f8a0f0bae26aa0b2c4e503e610742ce81f1154904b604a81870b6a15940338519074e341c053844f046a086c10c821d044a04b410381590cf20bf40ec80290aa104b604a81870b6216d42b280670a320e9c68380a7089e08d42ad854b044a07041ba8e3f193a0f240d581d901c2033c0968165085e2d120b2c5e90cae0f5c153846702ca2f82096c0e1019e178468c8037025a0f541748465056611dc54243d58bd2195c2f383d7086629fc39a89f886eb16c427281c1012a061c2da856500ce14641d38d07014e113c11a821b0432087428b82110ab6152c11284210cf20bec218820f0936017c301807301ee0dd420e8caf035616ac21c83eb086e038406785e10bd2346432b844d00b611a423183d5075235ec1a2808b150a05c452044698bd2195c1eb846702e22d2a233c9d50e6a290a226c0e1019e178468c844d05d2118c1968c3d059a3132231cc4b1506041c370444d81c2033c2f486570bce19141eb844d06fe217c44586f70b12224a226c46b169510de2a58b9f0dde033c2f38645086e2bfc2268171139e1cd451d444d938a1cd4515443788d62c0a20ec4e503e63a3c2ce83c686eb126427281c1014e089464e83c906e606ac20681d901c2033c2f08d19025a10741ba842f82e205ac5d3441d81c2033c2f486570dee0f5c15386f315110a9e0b8816b175104b607080cf0bd2195c2f08d190bce00dc09682e9056611dc54282a714f90ba60a28041144504b62fc83d708662f640968bc083b32e7c5aa86bf0dde051601b8e6a812b341c033841d0e7608e411f850d0a3215bc1d38e13012a07640a2868115a9076628b8513008e02d47778077041a06cc30182e903b1051611280671b3e107411c850d0ade14641d3823f1c26025407080cf0bce174c0fb842f18da309c6388145187e153c43f442f883a019c0298225047214342b78519074e08fc709809501c2033c2f385d3006e07dc6e0873b085e33ec21b8db31c7e11340d582c717c605a46154437844a07dc286856f1c2631cc37b810501aa1c4a04acba116fa02545d2442f86520dfc5458eb71401107603385b50b6215f429f8571047208fc28b8519074e10b40ef86b91c7e36fa1f9ce4b018e04e420e411b80ee046c08142f988c60812071c0751d0d03360d98f268103038c0708af880cf019c6d0838f00da0204132808106c2019c6838da1000a0f6436d8b1e8103019c1c780b7013e017c0368d07070e36841d28005044a020417c8923019a2c7c23c83df0d860edc4ab854909be35cc307866e819b019c0028d07010236841ec8dc101990be660a8b7317e23014566805302ee038401d83271cd502066cf838f016e0e1c1a28d071b4208942da83d90db6020417c8473154d0be639c84370bc2346450e814b9d3e37fc08281c1057d02064e389dd05ae277a033c3a5000a08940a58d9d01020d8470c806705f10b1e234846708be2392033c14b0e760e946ce80811c320d8407881a5073e09941ec85610db610bc58280671366244c16389111d2d0b1e5768af315c62adc21185d480cf1cec07884af04ca0d840d2822501c2033c2f385d300ce051411280e1019e179c2e9856106c2069430f88f311e23a5a033c22501c2033c2f385d30e7603c42578d9d1c320d840d28067028b27fc1638a8680cf038406785e70ba6178c01b8361034a019c5028dfb18c1019e19580530b8a019c23389d70baa2ef2040c3a5029636740d28005044a08e46e0823f0a1a051404083f308f60f6468880d90c5e2b3439c85e70ba6302c4f48dfb17ea3d9c5f4462f834a12bc2178b2f160a1a043178b468d030b5c56f462f81ce033c2f385d30eee187e6fd807d00ea29ea133c0910949020600280810e9202046e08d9f074a001413344739582109e16b8ac28103052c11f8145047214342898dc11b3e0e940d282250102109c2398c5f184e2e746388aed13fe039c0fb8177064e0024708447388e607dc30f8ad513662bcc3a98ae28c3f038406785e70ba61ddc6fd8c251ece30da239c9d1155e02b43c440818b6a16c41ee86cf085e12bc0408b2715fe1e1c07380cf0bce174c4df807d00ea288a040c6cf08e602043b8870f0c3e2b4c567832b0baa119c007461f8c3e0c8c007817705ae2b7230fc2d715ad020607080cf0bce174c3b6800900fa))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac1cb802b00320e1c1a28009000a16d42a5802d049215942158af700e6287408484430b3a1162039c0731592269c5628a0b0dd63a7c2ed86511a4901ce11280370e7a03842f085e70bc6346403c869101fa03dc039407980f2295c5298a59148e0c9441c407980823a7c4f289e113b2279c0b5894a80e7179c2e985e11a3201e408181a500e6022403e899c805b019c04780238032008c40983871b42019c2d885b50afa14fc2d98451022e035a011c019071e027c02f881307460e1c1a2800900ce001411285b10b6a15f429f851b1b2e087410d860f004600b474b8565036a022c081807300f226e4052873d152902962f085e71a32174c03e80a50296110a052c60d149d01e613f80791586176c2f2873c811716c42da853f070e138c1c7806d0e8e102473e8e8f1c6d01e6081827f00e60224527402d871e017c1c3860f0436138c036823f1e4610b434b8e3f033a17dc2ce8e36804714fc20183c68033019c01183a70a2a001400482250116019c01183a701d60e541cb85190056001400486e9044a16d42a580a50492159412d80d9047a029c3488e3d196e01cc03c81c10b3a006456386fb16d90066016845b00321bdc375402d954e00b439e40a78dd22bdc0538deb019a269c5628ab90dd62b2c0b5800e819b1cf407085e70bd2195c1eb8a57181e2f2c4f2816b0bfd029e6038ac718122f2419680e502d60ba2052c0670046023e37f83a680470014004822505e60174011808b96e6255c5668b1f0dfa2fe408c82d705822fc2011c00901760bcc02e83a300ce16d42d8853f0afa146c6cb821d0436022c047856502fe1c5422482370cb618cc0798023088a01e2011c59d1cfa008a047c53f1e461cac12d862d193a06aa045c2f300ba0e8c2d8857d0b6a14fc28d821b0012019c002808f03d2022c2b2823f1d12061421682e7012b3b6423a408b8012001403383a305e601742d8857d011616d2048ce990205023e2d885b50b36023c2b2823f030a10b40ce408f85e601742be808b8a7e146c10e82251e46092422785a6805b271c39a8a2e804713ac06e4019854e303400c8a56802f147c59d4009812a061c033808b002e011c05a8eef041a066c0ee81e1026e377c03b858f074e341c0c380b5041a07940ee819d1c7e0f4c179805d1dde04dc02380770b1e07840d28225004608d400485070d2900262b5851b125a23cc48989950e8207dc00480e10149008e09b804700ee163c11e8e4b1e1a14340ac86c10b4a0f241b5808e802f341c0458095030e019c00b802d0122081c106888900be248c11e8d6708f603340a085410722008c28880eb0782099a048c02d002e022c04a8067044a0704053812d074e142c28a80eb19c608f40668090825b0e8c409851b0abe04d2053c92d11e6244c07088ff0eb2263a016c08b012a061c033812d005a0e9c288850b0a2a0e54075856b014e081c10681470282017c2c7837501ee137472a81ad85f22d4a053cce31d8a139403d81b11df102961638144805b02940968207028e0bf401680291b9a025400b80a70116061c033822504ca05642a5856b160a14fc7978103020a06b45788aed03b31bac15341ad814e1bda052c0950116061c05280c102b303b413281c301b1029604a812d0116061c0338159044a0704052805305e6017405381871df209940d2814701be38fc17e8e950e8200a401681b103c613846ef8103020a06b44d9813d143106b60a282c716a505660e1856b0a7e15040d5869f011e3b3c273836d0956261c207412d802e08f2052c91311e623fc4c7873508a5005e0458095030e019c289850d0a2e146410e8219043608d41d380a5026a096c00b812d009204ec36d811901ee034c2dc83da802f081c1068159002e017c0cd819c826b061c77c826508f601840cd412d846a144c0c3825b025a005c7868135032a10640ce412d8a26143428b821d043204b4107869900be06b41ed82e709ce1bd20d6c5190a1a0f24047860f1d9d067671f8db4825b3b140488103085200a417e40a5814e061c2b58ef904ca005c786867901be03b47498dcd160a12b471f82fd07920dcc01481db07f2040c2058a8d020a280c466880c811702540c380670b6a16c42ad857d025a02940d68d070116011c77780770849022e0968095035a16c42be85b50ab6019c052839904b60e5406c83a30aca061c0458a91033a081c106805f06ea166c2cc86df15320b3456b8adb141e26ac7508ad8833b0e541cc83970b6215f42da854b1e8a13940ce81d903e60bd42d586df0d220dd407b840d04fe0d1456b8a0f13562b6419f8dfc83b31bac053859d057a040c0398aa1153e0f5c153864f0dca173c5088ea9132d022e09680a7012a06b42d8857d0b6a156c03380a50732096c1ca80d90aca061c112808b040e083471e81a50282017c2c7807303b2038406785e70ba601f44cc89bf01c2033c2f08d190ed61bda0ecc0a7173e1bbc0ec408b825a029c04a81ad0b6215f42da855b00ce02941cc825b072a03641d183970aca152c0c3822503823d140f880e1019e17842f48d190cae0acc06483130d220d14039808b144a0f5c51142b3844a038406785e11a32067427281c1193a06ac0f9859d057a040c03982b3144611dc04589f7069a27f2159c0e1019e17a432b85e70ba60f5c37b82b313323aa453a42b38bc2) (ReplayFast.packedGroup 6 0xde444a406785421762032c4a1095607b436b4027816e35b2012c109145100660338da70012009401380651b160e947148019193606b2033c0650012009471280f7004f01940048067004d032657b8efb1635031e6998de280cb019c01280091a5e36dc0b586a10a7e12742be839f0a3609dc1c38b4700ca3d9413e8b368177056c06b408197da05fa03dc6030479009e12f817e804b009400480671d160fac7568b2f040a0954066402580f6009c004853f004a02ec7b685a1010215f4063838f098a248c3cd40c7801214fc05d807b1eda15f40644027804a020405d800908e23bd42b48e8b004d02ee00480250a7e0e3c03680671a9d01ee03d8024810300946838009004a020403d853f0afa1034271835b06b206d409b8185017635146638e3d1b6902ee063879b0206019c26181448103002429f856d07ba009403d80810172061c1068e991d3a35140814081826e002429f856d0afa06d4005839f1aa215b203dc409070d009e6ac8703163d00962be8027017603242b4853f0012009446b811b12be031a012c57d0a7e009c03d80bb01920e7c20680670102031c012855c819309dc1cf855d1496198205dc07b03b1022e080821f006101ee29f80270afa002408f85a5093a031c6868ec5073e0e942ae80f900f61ae41038d9b1b3a3a6a03dc009004e14fc08f85a5092615f41cf80f9074a00ec1ee84a30812343418c811d1d8a04142b480bb0cb6019c0bd81bb08e2022c052405585620752013c00903b606ac206839f004e020446b8160804f14fc2be80c70a3609dc29f83dd0b42103408d807b00aa040c1b7802701920c5c65781650949076e0d581d98a7e00247b641ab801214fc2b68ec5081203e4033824900123a2c5a3855300ca3b5c7b2415b82b62b041138ab08313092c721409b83c2026a0bfc7070e91059605d81650b0215b20bdc0711d3a11d401082230d1905c6237807082d7045c6d341658cb6079c05d415d859e2d9a0adc0d7045a08a45d541598f5e0de43d84155825e056a0a5c189095d020665881ee80ef020403b414782f605720a2c027029904de24a84a7037504d624c8daa825b124c6f9407980f21d7207bcdcd07bd024674e809081af2eb45f2822b1585033641a8821040a20a46798826815707ec2a940a78062163c1784081810230841668c1881173d0c04540a59cae1c6c16d82d31841002600485b481173d9403285530c42022c14a804500862f4a045c0650aa60df444b808b11b100261ec8009012b03bc36d408f8a4a19f2045c0650aa6390c07386ab1e1100ee01b803b006a26b2040c2d105ae30b2004c0090b6901f6179805d1d2a360203bcb8b16f20b245c0407380862bd202ac0290f5900b671a8204805705cc0b38aba803331cc1ef400f94460d7c59c4009800a158c2b38009074a003c02a8019005600b202ac17502da05cc02a8bb48057159c2b1802b00e60c9c16d8b2c80e70b6c592402b80e60e3c1c380b7068a01dc16d8a1f008200ac03cc0e10e1d01de16d89ba80e70b6c59684e9164d00b61d2856315fa00b41938b02805b158c2b3800f003200245b889b515f22c0c2748aff071e0e1c05b834502ca286c349802b80ea00d42e4802b0ba207e403e4019815e02ac4da400f8012159c587800900e60e942b38563000a006457b80e7001e2c5c1c780b715ee109c0738b1d162a28745888327008208a40a2400f805a003c4dc401980aa0062007c00f162901ce04f838f0e4d01560b18e0f0a4100b6191832b180500660b781771761002600480190ace341c593401980320024683802c804b0094081402d85ae2cca00cc0090ab2159c2b1857d000a0e7c1d28d07003210d45568b7917362d6c5c7822b084620b2015c2091a3237fa004c5590ace158c2be8005073e0e9400c802b001202c40168b2506462a5c4dd8081001d00b60588435000a039c0168323001e26844db89c30456108c3868144805b10d4016837f0656224c0aa888c805b039c058800515362c241158709028900ae21a802d00562dec0b88b56805b0ddc5ca807700aa00b4039407786ee2e545488081136a003c57e4073938a2d64056800e805b02b41c089cf1396108c446402b82de05dc5ae4019921606047b48eaa801300245968171160d00260b781771615001600280670012006401580730dba089403b82250a963044566802d181501de6088acd18162dcc19480e50162033c37b82050bd2041432b83d1075201dc72a8bf080ef095c1288721028901ce2d885b500560064033844f00e500b619480e519d2033a015c02b003216c436e85b50a7e152c2be8019008e00240338005044a1c9c016810500ee01cc12c83f30b1a040c10c8f45013a0a8c1a28af713722a5439e80e10bce17a431b8657162e37ac1eb8383067e3002016c009000a019c39382250a9600b437b8af680e701dc29f80471b3e08e46e0823f0ae2146410d86030d82040c0c283a705ce0bec7998094805b2b2456381d9154d008e12d825900e10066016802300320e1c1a28da10012019c002822500e630445b98957159a255452d838f13d20394067806d0bc2346474f8dff020a041c0e08bfd058a02646cf4073844a0da45b98acd14b601cc0848e79182501ce05186f6805b008c015c0090e2d008e00c8da100ce008c1d3802b072a03640338023074e)) (q (ReplayFast.packedGroup 6 0x9562a38e82849b1504296408980be018c0e081fb0111091e72a8d6907c60b0a105c1250581080e7a68c448327021413740c78812064c04188db04aa020c063887283a7135412340c78106031c42a82811a82330435a8861111d031e40580838812138c12682ab0502020c06384090327389415e8746810707ec04140c78ffe20141058701197a080a041c281096615ec2678193052a074c2c184f309ee031c0b580830c2e19943338f39065e335a0e9c193099e15ec35886a90c0a199464381d31e72123404183771e0d0aae20482ab056e14fc799880e856f0aac20485b51c4a203a155c1c1049a21644078189800a07ec0c48834848f14ec0a88246849b001412a887704aa1024155824d1f6a21c2126c255107a0aac12682048557102429f883d10363ccc11a87fa849b117440d869d0499095615d825484df3e7c15584cd06620de41a9422f845e3ea20ddc335050209bc14b86a91baa19f430c84f5037504060b9817709d903fe5c5859d1739024e0498405056e03fc0d0810106161c7a1cdc39b11650f8e2a3833e87970f2c1dd8da685070f6400c420d8f6e00143d0820d0f521eec70e86a9190e0a0c6d487a6841b1ed410687a10f761ebc3db87a7051208d470e82270f3a1aa41f5865918ee3bac3de41af866606ba106c0050f6d07de0248a2881130834034c06916e500362f78d1901120034739406983ee05fc0348b1e87bf01a40bf43dd875a34521ebc5ef026d0f56074832d1bed017667d85e700ba186a1e9c6b91e450f3e27285a4876309142a683b087970cfc69041d9869607621e3c54b009e150c1e383a3067e0b2c6b48f22878f152c027857d0a860ea41ff8991079e193c2f182cb121e15c40728e8d1ad10dd619f80dc84730e541ba420b9d4e0a4427184b304161fec4ed82810d5233b464382388407200c63d8fa907260fac3ce87f5040616d429f8e5b0ff6323429280050fe1080e3fa8f9b1b1608141018808818f0a54063816a84df321c14b826f09b50906140819307c613cc27b843b04810ed62a1846d0cfe0ed42b543bd800a20921d7c57b09210eae25a8f1284fb09f414cc29908950e960028820853f0a7c14c82a5107603e43d242678a4a084c144824b074a160c23e8266874b0ad429b86af0c16375a1d1c543069d0e3e0a0838e874307a4408439b87e20fec44f40238602008a1c8c4110a4e03c21c7c54307360d7a1c6c65d0a7e39120f6cd6d0049005600a81ec82ab00540aa4389802a38ca1c1c0150779077e00a81de82630054098413b802a04ea04cc01501310b0600a82c0836300540d84375802a15da1b8c0151f190dae00a879a86c70054677435f802a365a1acc01506c50d3e00a8d72867f0054718433d802a0e8219cc0151a990c9e00a84ac8647005428d403f850200fa0bdc4e302f50c5e15a8e5e80cf140c03342d9820e2c8a080c1a1020109c66b6801684770a74298423787ee069a101c51d1ef61abc31885750992117411b843e8403132c2c98700807f00fc100410f853a043a0fecb491602042451241dd802a08647318d9e835f0fbc0ee41a7999a33d4278833309f63d641f040f18a7a10f2065c28104e1019e29c864a80bb03840fe402387da0eba00ac023002a16d2011c0cb002b12ec011805d05e6005416c8e750da6241428b823b0b620064418402385b21f3400ac4bb062e0b640d785090ace008c101805f00ba0bcc73a8661002a0afc0d38066804712ec2b485670836107c73482d9030e03c43168023000a250c3c7431785b212ec0788d6485b312ec16c856712390b66495895505b225ca033c06712f50bf63e387d70f950046191801085f3061423a42e980be0e3a167c173092d053609681b5026a331c0a6415982b21eda080c10100610b2e73a83db01a50b2625f8616858f0cfc1c4408b811612a2162c4d905320332159c0d104b90a9e1538b99064a2e3a153c32906462e420b8c1710fd90a8e5608169157109fe0ba888484cf0a7c29b8d1f1c9909967c08f3484b739d465980d284b314d42da425780da110212ac4090e8e16a20eec39303b9094629e83fc845b0fac63d414f87da15e4269814e831b142c1d3414f8602104c1c986ad09fa08b432f8083031a19d40a781f28483185c0b5423f991634e20e6c1cd0cbd08e61378f14846f3c6c12083aa846b092c79e422f8b7e1acc430422d866a330c7c442278a4a16520e6c4b50399053e0a78338844b0fb44534223879630d210ec8111869083e6d0833d071d06be28b8c6f047901ae035838c80cf019c0d7420986d63b541b64097812e00a475941f9896636e20ecc10901ad05760ec8b7f02ba2dd20fbc7e517f20b345fe41f1988a0b6460941ef89ce123a0f6c5570a3507961908c6283c714746de41dd899632141f040cd819a23720edc5251af107660ec82cb05922d920eccb7705aa2da20ebcdcd1ac9075600287e2837716fc1f041ad800a21ca0d5c8dd10e6380442a41a98b6a121a0cfc047009a0db20bdc33706e105e615d8e9082d70a54790416588da326a0b0c4e5033e051c0f9415b8966170a0aac1d703c612b20a2c4b319a61c02065c0cb1e8d0096582802516a104de051822e815b02b40d440d781c2035a08fca2115f501960fa8064811703fc045411d896e12e208dc115069d03de0bc815481af02a440640cd915a) (q (ReplayFast.packedGroup 6 0x1b2c4b0896f1cce042447b40d7806e0f4473b864f0ca6001c2f18cfb04a6033a03ac3a912da02f473b8908806b23b44b5803511ee00e608a8cde806b248448480c101ba041406b8345069235ec4b44013924200f44ac896b019a105c20a80ef007225c40a588f7008223b401a807501c6036405e80131211038e20a83a9076e0ee44b7896901c6177c752403981de02c40668417082a05dc19580391266060425788f711da010401a8e2f00ea04042db80bd01b100e60bb80390202025201ec187007a23b405a88f7124225ac48481d912de23a408c82c0839b041468a40b9817200f209fc417082208ac09f41bf882610442a78177065a11aa0a2c41508220bda080c3b912d20114066810106423ac2080c41508260ea41dc896906420c12066c92101c22422044c2c11aa9019e0df80cd114e223c0a2883100ce040404485231195019e1c385b100cd0516066888f01f221cc45381bf03f214946d886a918ee040446e84d71c9a2152080cf3111663e6445f40cd83ea03e40df81ad03f2033444184cd028a1ac4332810109dd051604783a482030df4441837b099a03e442f873f0e8606b40fc810510820a4c080862304da0e92066c1f501f206fc0d681f9020a05143a888630eaa073435886a90d6a19946768c870b8207841be837f019a0404149884482030b7417080e7020237da066c4cb099203344528f31057a38ac44d822d1139078627784891a0a21120e6c08f077905160fa84cd06f205120dfc0f9070e07d444988db10ee3dac4558cf1096a15ec26683310d161a24343863d037e262c61f826104d6019c15e8c4e837f236c44985b10b6a14fc7988f33116e230c1f58393038a0bfc180800511aa20d433f88cf04a22162033c0f9020a07d40338c3f035a224c46d88e3115633c4265868718ee393442c41ad9e9e0a040d640678382069426c82c51ed60a0461a81e114da04f44f9405580aa0fec1808066834702c41a38002832f0ab419a83f51b8e13fc27984f90a02065a05fc0bf07cd004e0098934833f0fc4730416587320884191414f917e01fe1fb820c80c309d4030404f90ee15f40a788651e62151c106883d009e147467f86af0c160d3c108823a809f01fc0a788651e620594102804f078e0962027c165029e219403f819f0a8e21cc10284e50b5620f4798857d008e21c4264853b04b2013c069824705fe15c422b864319fd067e0d1887280ff053c4328f31041a100c4318869072a067c027887300fe068e29281e680ff33fc358863b00fe0bcc1d3419f8a3a067a0a7c14f040a21a40f18cf307da031c431414f829e08344398869045e00147a7414f90e614fc25e84e5057a031c799886910c60fac0a78f89039a21c20b2c1a30a7e3b1410681bf06d22194434816510e620f4437839103cf001440d416589ca068c69781bf06d214fc2d2829107d63b142be816503d215ac214836a82cb079c22b816510e22194434853f0af20e4c4398c7b107a132432f865d0cca39146d78cdd1c72206a0f4c01910e5079e29f856b1936079a0b2c53f08da05942b581e780321eac433887b10d61f54145822e837f068c0f3887109ca14fc2d28ec51a5e15f420683b5072a35541ec820b037e38fc73a41e789ca068c697853f0b4a3b142be8439081a0e546aa83d904160f246598e74834721a410281e710ee218c28e8f990345079e102887710d2031c0d181e38a3a3e2c10641a390ee081428e88651e620da4434820d10c6067e67f86a919da0f920cdc4df1f4d05ee0648b2b05aa047a049c1fb00d1007600e809282e300741c74149803a05ea05dc01d02e1022e00e808a80f7007403d40a7803a029a048c01d0781022600e819a80e300742ee4065803a143a031c01d0345018600e85ae80bf0074177404d803a0cda025c01d0b1d00c600e8030809300740384047803a33946e7831103ce055c2b183c5073a1c7a019c4b11f0500860f88ba2803f14fc2b5401d85d200cc3c28781003a00cc3ba84b300921d5c0cf84e7008e0fac14881e304020084140824d04de03e400f8870803b00740448774808f013402386391d9d00ce00e804903d200cc030805f00c604140484049803a0192019c04904aa1bc42a2876f00921c8c019804b17a901263918545057202ec3c786f902a2012c0248b0c81770ae4044c0890de100ce12e803305361ca2019c25d052205242a28063017611e414d85450096011c39780330e4902ee14880470a7e169427180bb05621c7404281f681770a4429f85a501f2138c2a286cd0d921b1c0a880ba84bb0a440a486f104ab18e424283628293052437882950e6d07a63ab820d0812067a019c45d00650526148857d00be012c023806303d218e424284e50cd60c9a081cc4f0692312205dc04703ee01340258bdb06922f7a032c047009a07dc0248b4706922d02010c7690e9a333468185910a521a6a00ec01d0b61007e29984d11a06184c3998ccd0e61007612a85990b3a16d41558775009a011c1c58005081a0dbc25582f500c2007c00e8021008e01240318103029a01940a4825d093e02ec36242ab84aa1e0420387230a8a1dbc3b2875b072615d43ba80050e16387429282131e0509be1c5840e84ab011c026836d0eae1d942d8804d009209bc1f682550eb509be2d88545009a1dbc448875b060231943a283790ee9) (ReplayFast.packedGroup 6 0x3dc73681b8807b092416b815c80771394664403782ba2ddc16682d317c900ae16c8a1e804f1594792401583420532009c14f11b900461448048801b003429f812d00a6151c36a8597057619640088bed03da0832008c00d025a014c2cb817e801b04b42d185b5036a04b409a805304ee004400586591c7a168c2b287ed057615fc0068567002605041d18339041e095c17682091ada0054064820c802b1bb40ac80ab1dfe26d40fe80590736328401e8b92802304b42d181b51c8e014c13b82bb0cb238f42bf80570fda11542b18185033a005401b854b01e602ec04f805b004e00ec03c802b00ba00440b982d505b601cc153861b170500464dd8b2716520044592405d96222c3c16b8b6b16da0b3c4e3803d16dd00ae03c805d00560a8a02eca9f134202b454d405b82f6083202cc7111521015e09681b51c8e014c13b82f90afe0c8c1cf8570802715fc07e801280a73d6c6cc4051820629ba024c5ad0005011666f8b2e80870bf4001404187ea06ea01ec0e5015900e62bf81dc805f00bc0cd40378a220e0a01ac57f02c9006e15c8160801b03b404c400781fa00c2001cb37006a2b7c5c48007188603a400d8041188a000c5368203001a04da001c003007100d60218b88800f0254001cb89007a310c07483a9000e30dc19283d10c9a34640018c39003627cc05482c7187e381c00d804114da080c74f4007800630e41e18b89007a310c07483a912ea0cfc01a8c3f06520f4432786510bc617cc1948b89016203a456f8edf122a001c0828d69006d00d60018c3905ce2e2401e8c4301d201046228e0714da0f5c0208c451712080c1068a6d0146000c61c83c30752006c68c85cd011a10040e0858b022e022c10e400380820bfc00180d30409000e0228c3f075200f4621831f00362e2407483d10c9a184418182e305ca30dc1838653006a010c001403582c6118401a80b9188e01a4744816d176d01161d4801b007a310c18f8b8901d2010462283d10c9a184418384390ca618dc17f8ca912ea02c40d1838502c6117c62383a308f100f65c48045171200f461f80b100a20ee461c83bb075225d4024833f022a3482024c01b171201046228a6d04060a142fa8136807b2e240248043007901260228b88807b0ee461c83a9009203bc01e4051877230e41dd80ef075225d402b8059063a0c6c61f8c37067a030c01e8d2080932e240208c45041a3d340858c3511ae0f7a01ec10500362e2409585ef0bea346408b8115186a29b4142808d0642072c623807117f1006e00d803d068a010462280c1022a29b41a58c3f00d6036201eccdf00370d145c48041188a006c1068f4d021630d404d83de80370d1402083950092006c6c582648037034408283a917120124621801b00a230fa00dc105068a2e240208c45008600f468a8c39065a006c18a8c47089201c408b811501f20e8461a404980920454536405181620ca468a4049808231141a2834d118230e2020c0490f720102022c0e115bd01060228c3900922e240218c1f01ce3a2c621804100a6048c7388097186e30fc4f9805b00a202b2029c04518723a2c62180411712010c029805a808b3a2c621831f1712011402480430f72016e56f8037188500d660f816f006900de5c48037183e0b6c5fc80e900ba307c0b4816f17a22edc0978caf044500d601a8bb6809301241db83bf18722e240218c1f15be310c18f8b8901d20ea406b4049876e310c1df8c39063e2e241d48043039a35aa021c0a913e50106194801b1c0a30fa01ec31f07b900d660f897502d205cc0bb8bd117f2077c623401b863e0c9461c82e7186d004e02583228003245c009811912de045447b800112ca006c4b68325124203340a285fd0be204da00dc0ef0db600044b28415082610441d483b912d20c6c31a40138026388c4b64013800225940668325028a17f432783d10752337a000c01b121200dc0098949000225ac05980cd1ad6388c66f892112b225b41d48173065200d432a86530bf618ac2198cfb027e06fc4b48043126625c449e812f1d5d006e0098949022e01bc4904001924200044b688e90796242400d896900262524057800112da0334082812b0bde18440778415082639cc05e80d91d1604541d4896f11ee0d34184401b800225b407788e90e5a0ee400d80c50186320a000c0131292248408080010d4e03b403a4001800225c41968013129205d4082803d124202bc071896905ce016c0688049016e23dc02083d480b7033475988f7008237da000c92100262524474805b000224f404389690202038c0b9816d12b224cc076844702620e22080c0371211038e02280af019a105420985bb0c220c141d6896f024a01ba043c2e706ba38b4071400182ce000202dc1050026252449080af019a23a402d831f12d20b9c1ae8e2d01c624f404385c71a59038e757844902660bac1934087882e104c071403d80262524490803d010e25c40c5807481c7054c0e381c912c2048447b408782c60cb4000893d02fa01d616d89588003041405780cd000223dc090806f85a62582000c043082e104c0e481530b8e18042dd85db0002021a01ec06f0d4d004e6838012806b03341e8401392d600f44ac801312da0ca401a83a900ea24844b5896d065202c44b68921019a105420983d11a2a193408286110d4e0c14037896905a2)))) (q (q (ReplayFast.packedGroup 6 0x3f4655803100f6025402a806f11ce1ac4179866d01e90256148804300a622fc05183f1116501460298051053a2152028c83101122374021809111b6149402886af0c0e025435a85c10d5233b431886b10c76014c45f88730ee621541258231012e0b7c16e8139024e04a40b6888f066602fc2e58f870aaa081408986590b0a027c7aa40518086236c0288582812b236c2928855012a33fc447409580a61abc3058dbb1165024645f805311b6014401f408d83423b6418780fb000d022642a8053117e0fdc6ed88da80ff15d414685050d51015646d88611131014e029820d00aa3cc4405820d01f2083402a80c710e622fc46d80510482229a02ac20d00aa081407c81aa80ab014c02a88dd072a150c1af88db10e60d5c42a405580a60f646a9805300aa16c46aa40658b62007202ac053041a0f642a185b10386062c1598535199e10141ed4053841a22fc46d88b300a20e4c447805311ba0fbc63a85bf0d660192029c8bf111e22cc1c980c7012a31d42df86b311b60194028c1f911b5010e00588da8047010c0118a6b020e30c2021cb7f146604345c240238216299200fc11f165608a402c4017803e010c29f85a509c60f3c686805300d23734710831900aa008c00b889b100603e4028829510c9005e10680db002d015600f8043003222ca029c01f008622cc00f80430a7e0f3c0fd8802804702d4713401f9a1a007c4698043003214fc6c28d0d003e2354469853f0b4a138c02a80231f42197a011c8a51f1222f200fc055008614fc2d284e3098e36dc1f583cf1a1a008c46d88ab00320c040448c49003e115c34786770ce61904345811d0fce014c276848106aa073c03f405389c6124c0e381cb17b6014c5404089808614fc2d284e31a1a0c6203fc15f17b5008e02a853f0b4a138c26384a303f2008c03f88a70112352442240898ce219cc2de868b1b1e3874276811d114620940fa81b70fb501fe34786710b7a019600585868047010c29f8457004600642b540238a7e1694271804300ca115c2b583cd004622fa032c457114e006400f4055808614fc2d284e31b6e0fac1e78d0d00aa006440488010602019434786770c8207143ff406588ae007a02ac53f079e202a024c8b71156015446a40439b6e101c10680431b6e101c29f85a509c60f3c00b40439b6e101c2be8088804316d4034401d8016000a009c01d041a004c3f4800b004201241ca854306be1f4c15787de80431fa43e482670f9d0076009857d041a00841d182110086002c3f187d30966001414b801c808708343e7829d0a8e0e541af800b008631f415c803718e6020201bc659057200ec6ae8257006d010e005820d00421f3c14e857d0746081c7aa827717e500862a385b5004206a4671808c804316d40ea8042803b076c3e44013841a1f743e7801303aa1f22009cdbb0c1216f470e87e280170a240058821035a0a2c010800b00261f62005c28b003a0754005401d835a002c01080139b1a0a4407c800501220d7c2948013117e1adc46e400b897a002c01081ad051220cc28e8cff0d5231dc41b88290a56237c3138f511dd2209c41287f1003a0832010c021015a3d2a010c28900420194410800b035a01147b083eb051220cc28e8cff0d5233b4352882880cb002c010802d0522002c14480211066147403f806509f6140c0508cff0d5e182c122881681430a24410406580160a24419851d00c901fe1448021105101963418820804306b4022809106bd002e00581ad051203e403280a100fe056c010882281430a24005882880cb002c0504021834e20c2005c1ad00160a2c07c80650ae6103c6408d9f01f603f42d882190afe008407581d503660d7c6c68f2f028205542b0818d009a0cea032c1ad01f2320407e854300ca05c4148800b05161f3c3f4828b0a6e1f7c03f86b681430a2441b800b8a9606b414480ab041a02b44148f4b0e121c14418881709660a7441083330016209c1c9853d1f523e2c1f8865f0cba198c27b863b0c1619242f68cf7048a0ecc67c816905ae093c18f861b02220e0405083428017205c418820d0afe02bc3f88659057231f41c380fd001634047b280770582003a057c23904222084106829d015e0fac2018193104902be29a80d3078e0bfc18881d3105d02b60d6804505160d7c04881d48017002c01b40ab81f206b2054c2bf1d4d006e2ce849b0036146413d401b8152011407c84990b6a16742be80350646068407e8031098a0bec1788e75081a0d6c1b3801b04c502a62ce80450b6a068401a820701fa00c426282fb074e159c01b40a380062cc42ce8b34813f066426181bc810304143538b30801736340058014808b026429f85b50102041429f8547008a097c5f68e551e8a09c2022c1051b3e00b4022409b805a2cba040c53f0b3e165c15c81050a8e337c01281ed11ae020204cc0f9041901560a884d500a9025e1098232812b22fc11288b2811b3d54034407b828601ea045c0af1e5a0cac19681e4807b0b240b5403782ba00dc01e82d105b62fca043c2bb1b31005e04e8016805700ac57c401b86e60c3400d40578af2015a03ac207012501ce72788c902ae1892011c539004501c610b829d07260fc463f85eb021d01be07583a680d7306c2ce8c1680bb013c3fd405b843605047374057842e0aa41c98273033e0e4c7ba40538946) (q (ReplayFast.packedGroup 6 0xc798801d0fa6206c4328525072601fc41e401d83221f743e483930a4a32343e740198d62007c0d286650c7e18ec19a84cd096604141bc8f9f07560d041a1845705e604f41a9835107d60bfc64e801909ca0af43718e24803320240198c9b100d005e29e8d36801b238c004c8c3001a002445b83f107da083404188aa8013003445b8859003e005c02e8009001a16d410b853d0726007c199880f052600640cf807118fe198c304877880330a4c272877f0ef614fc00c801f041a020c15e8f331ed60e1c4558979099a08fc00287e7032a019c0f58bfb014a3a8c07f856501be3134189808a802f21640c488768013216400f800910ee005c1068083101e0af4149801c802f007c004820d01063dac1c38877099e0ccc25a898b000a3d3c1d74009866621dc154853d0012015c102838d033d003600b83871ed6003400f84b5004e008410682bf00460a7443b89790486203a010c00d101e21dc0fd802110b200940e88fb711a9009e19883331141009600b8f6b001a0e1c012801f096a21dc455880f10b2230c10b81fb000a075c7a7894f00790096203857d05060e8c1658f228047213c0128846802f003404180a8801b00140108f31001a3ecc2018ea705220da4021820d003e013c40c883511aa00446e8853b002e1852006c01f009e3cc442c88ab041a00844618023000a085c1498331001a374430a86190c1616fc1f084fb0489009641f81970fed008e1fa88c2804321641258012803f224c010801f1129008601c800310be00840088217041a0a5c259800b004635e2010c021004e3dec3548c870006217c00280251cfe1ffa013c00310be1494002802581961fba010c021004714941d240219e62221c001885f11160fa4420401f80720a7c010820d01f2007a010c0211f561aec2de800511263874410402187ee222a00fc84110be224c028847f104100761c38f6b189d006e42e884f109606bc42140178c16091200ac2971af9004e0028834801b003441a4011841a00e4001885900a220f440b82970966003e2928d7c801b20a4020882480130fc41c9852f042e015c1548c7f0c12191c1d8400780a2000c00380110006238c449820511860ccc461852b01f208346ab8859056a3652003c8350b6a0072001c0f9041a001c004800d1b9a03ec06a80031d9a203c00e800b0b3a047a004c009001b0ae40034009801e0034004803900d20084002800f000e167400b8045006a15fc06e80d51ad21b3c06985850746018473a8da1059610a410f83590291003601c8003001a0fac0028012801f041404c40078006011404c8105000e06646c68d990442003c2d285ab0b6a0fac009801b002a007c2068f65006e357c0f980fd028e01cc2b28076803f00540018099000e36342bf8045001e16ac1f580131b3208840d0804d03de20d441488211b4620b200dc0030132001c6c68045001e16ac1f580131da2341c01d4015808a000c04c800f0b4a16d42a585ab07d600e400a88c3109a1d7c3b1800b011e0a74125806b0d5e1ad470f856506c2182c2e08127025230cc6178dbb04fe0b7200ac039000602640038d8d0afe011400785a50b560fac00985b51b3208840cc81050342005442c829d049603f400d8ef3081a0e1c01b8f6b028e308431280268037100c02681ef116e0e444674015801614940478001044e1ad442085c1053a092c07882dd110e07d4753803680271fc440788050ffe002c113400f89ca138c40787f5100a2004005801d053a0fd42cc8c30800f003c79f82210342001c0d0800f00523cfc11086690b6a196401c801b06c6013419d8054801f081c04c8105000600240078bf3053a1fd2007c0030072002c3e18287000a1fca004c0390fd607fc009400381f2083400481c1040e007c6c68d0703ae03e47668dcd01f60354022802b001e008c001802d05420202001c1c10006007c004820701f200542cc8d8d03ae06846cc80fb0b6a00e4201804d0032331c1e940239d0200b4011401f807200140e08009040e03e476680030b3a373407d80d5041a06940eb811f04d201e400f805900a61874067401581f6068407e8031008a00bc046840c801300e40fd8003002a16740288009001a005e7a58b108013070408d8099020a000c00a85b50b3a01142bf803900120dd41b880351aa608e409d86a30d9e087c1ed8da10291005604c8105002a127c66f86a71ad603f40608003038201140d0808d006216d43678e7505f623f200ac099020a0704022857f01fa03ec04e8d6d09c63a041b3836500da068400a8031014e012c17d807d04f20c8a001c0031b160094350801705760074106885904b6012202ac2831a6901460028038800700e40028025038200e4049801705763734353800303ae2cbc02280391a0e2d1c0168403003215ba016cf650016092c42c4025804a00e401681c101f2097c0fd80691b9a036c04d40258072014410c804506be00b401c81c100b6021c66f805f041a009427180930afe18a40d88482804b103404e802480a7002c147402d807200140e0817906d200e412f820d005a014c042809d14c5014e4558f19104901460e08074802b363400a403b857200ea023c00b0e01010e2a1804680730244439805100860224029810511b615fc10c8d9f030608f40018d87027216d42ad8039074604ec01a839700c6) (ReplayFast.packedGroup 3 0x8d440d400991c6000c000820d096620dc43c85250029000e00180650006238a000c001000a0024471885901f221dc7a78298801300040018008800301940058003010600140008017104a218c292808f042a1aa4643816b10023cc444d83e91089005e041889c8003001400c8001003a005c00f401d9c3a20a200bc0030d621abc332860b19e23e7c0fa805d1052201427282bd1e62065442681eb115e0a4c00b4001899a000c00585750fbe00044148869051a0644358848b003d00660238335099a0014001800b096615d435880190002199c00e8021048206443df40218ff6063c3e9401d89660cd426685750cce))) (q (ReplayFast.packedGroup 2 0x9f443680070426002435e860b054a16c4342400b8016004c000820d0006002435e860b054a162c00385b110b2084c342400b800a000c000820d1e9e0abc43b40099dd62162001c005000208340048011053a002c00184b3001e0004259820d007e20a2001c0030019002e004800310ee007c000801100ba) (q (ReplayFast.packedGroup 1 0x41068003062e1aec2de8046800b000c2c580070036001400388350002083400180090d7a182c6dd88b6800f002c001858b00020834002882b109e) (ReplayFast.packedGroup 0 0x1c800700060014000820d003e08dc4264007800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19839 : (runProg 6 (evenMask 217) (s19839,get4 s19839 0) p19839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h11 h32 h48 h64 h74 h77 h78 h91 h96 h100 h106 h110 h112 h120 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u80 := (R u110 (R u78 (R u77 Z682 77) 78) 110)
  have u70 := (R u110 (R u78 (R u77 Z687 77) 78) 110)
  have u94 := (R u110 (R u78 (R u77 Z688 77) 78) 110)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s19839 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5261 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1198,(R (R Z6877 u64 64) u70 70),Z1198,Z1198⟩,⟨(R Z2426 u48 48),Z7662,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3501⟩,⟨⟨(R Z254 u14 14),(R Z5586 u126 126),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1504 32),(R Z7021 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u53 Z2724 53),Z3803⟩,⟨⟨(R u77 Z639 77),(R (R Z6110 u74 74) u80 80),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1782,(R (R Z7197 u11 11) u80 80),Z1782,Z1782⟩,(R u57 Z2927 57),(R Z4254 u91 91)⟩,⟨⟨(R u68 Z1008 68),Z6610,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2046,(R (R Z7447 u80 80) u94 94),Z2046,Z2046⟩,(R (R Z3179 u46 46) u64 64),(R (R (R Z4668 u48 48) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z5356 u48 48) u102 102) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1280 121),(R (R Z6907 u11 11) u94 94),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2560,Z7699,Z2560,Z2560⟩,Z3614⟩,⟨⟨(R u4 Z335 4),(R (R Z5730 u109 109) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1561 32),(R (R Z7048 u11 11) u74 74),(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R u117 Z2744 117),Z3861⟩,⟨⟨Z748,(R (R Z6309 u80 80) u94 94),Z748,Z748⟩,⟨(R u4 Z1828 4),(R (R Z7238 u11 11) u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2950 57),(R (R (R Z4343 u48 48) u91 91) u112 112)⟩,⟨⟨(R u117 Z1067 117),(R (R (R Z6731 u11 11) u70 70) u74 74),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2164 106),(R (R Z7482 u64 64) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3257,(R (R Z4945 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R (R Z5447 u48 48) u91 91) u102 102) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1343,Z6953,Z1343,Z1343⟩,⟨Z2639,(R Z7761 u94 94),Z2639,Z2639⟩,Z3686⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R (R Z5820 u48 48) u109 109) u112 112),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z7107 u74 74),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u53 Z2763 53),Z3885⟩,⟨⟨Z895,Z6425,Z895,Z895⟩,⟨(R Z1945 u46 46),(R (R Z7277 u11 11) u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z3027 121),(R (R (R Z4486 u48 48) u102 102) u112 112)⟩,⟨⟨Z1129,(R (R Z6761 u11 11) u70 70),Z1129,Z1129⟩,⟨Z2234,Z7547,Z2234,Z2234⟩,Z3339,Z5070⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5528 u102 102) u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1443 u91 91) u96 96),Z6986,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2675,(R Z7817 u64 64),Z2675,Z2675⟩,Z3739⟩,⟨⟨(R u4 Z557 4),(R (R Z5851 u48 48) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z7146 u74 74),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R u117 Z2845 117),(R (R Z4164 u48 48) u112 112)⟩,⟨⟨(R Z969 u91 91),(R Z6533 u94 94),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2012,(R Z7411 u80 80),Z2012,Z2012⟩,Z3088,(R (R (R Z4622 u48 48) u109 109) u112 112)⟩,⟨⟨Z1163,(R Z6821 u70 70),Z1163,Z1163⟩,⟨(R Z2316 u46 46),Z7625,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3412,(R (R Z5172 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5293 u48 48) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1231 u120 120),(R Z6887 u74 74),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2447,Z7676,Z2447,Z2447⟩,Z3574⟩,⟨⟨Z303,(R (R Z5676 u102 102) u120 120),Z303,Z303⟩,⟨(R u32 Z1513 32),Z7029,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u53 Z2729 53),Z3827⟩,⟨⟨Z714,(R (R Z6129 u74 74) u94 94),Z714,Z714⟩,⟨Z1791,(R Z7207 u11 11),Z1791,Z1791⟩,(R u121 Z2936 121),(R (R Z4287 u48 48) u112 112)⟩,⟨⟨(R u68 Z1015 68),Z6666,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z7452 u64 64) u80 80) u94 94),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,(R Z3183 u46 46),(R Z4686 u126 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5390 u48 48) u109 109) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1300,(R (R Z6916 u11 11) u64 64),Z1300,Z1300⟩,⟨Z2598,(R Z7731 u64 64),Z2598,Z2598⟩,Z3620⟩,⟨⟨(R u4 Z345 4),(R (R Z5735 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1565,(R (R (R Z7072 u74 74) u80 80) u94 94),Z1565,Z1565⟩,(R u117 Z2749 117),Z3873⟩,⟨⟨(R u32 Z766 32),(R Z6328 u80 80),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u4 Z1836 4),(R Z7243 u11 11),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2999,(R (R Z4356 u91 91) u120 120)⟩,⟨⟨Z1088,(R (R Z6737 u70 70) u74 74),Z1088,Z1088⟩,⟨Z2189,Z7496,Z2189,Z2189⟩,Z3261,(R (R Z4972 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1394,Z6965,Z1394,Z1394⟩,⟨Z2649,(R Z7781 u64 64),Z2649,Z2649⟩,Z3719⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z5838 u48 48) u112 112),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u32 Z1607 32),(R Z7113 u74 74),(R u32 Z1607 32),(R u32 Z1607 32)⟩,(R u53 Z2807 53),Z4080⟩,⟨⟨Z911,(R Z6453 u94 94),Z911,Z911⟩,⟨Z1984,(R Z7284 u11 11),Z1984,Z1984⟩,(R u121 Z3039 121),(R (R Z4498 u102 102) u120 120)⟩,⟨⟨Z1135,(R (R Z6782 u70 70) u80 80),Z1135,Z1135⟩,⟨Z2239,Z7572,Z2239,Z2239⟩,Z3353,(R (R Z5081 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5559 u48 48) u109 109) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1447,(R Z6995 u94 94),Z1447,Z1447⟩,⟨Z2684,(R Z7831 u64 64),Z2684,Z2684⟩,Z3763⟩,⟨⟨(R u4 Z564 4),(R Z5914 u94 94),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1692 65),(R Z7160 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2878,(R Z4194 u91 91)⟩,⟨⟨(R u4 Z978 4),(R Z6541 u94 94),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2022,(R Z7425 u80 80),Z2022,Z2022⟩,Z3098,(R Z4640 u109 109)⟩,⟨⟨Z1176,(R (R Z6828 u64 64) u70 70),Z1176,Z1176⟩,⟨(R Z2321 u13 13),Z7635,(R Z2321 u13 13),(R Z2321 u13 13)⟩,Z3420,(R (R Z5177 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5297 u48 48) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1235,(R Z6893 u74 74),Z1235,Z1235⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7681 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3589⟩,⟨⟨Z322,(R (R (R Z5690 u48 48) u102 102) u112 112),Z322,Z322⟩,⟨Z1553,(R (R (R Z7038 u11 11) u74 74) u80 80),Z1553,Z1553⟩,(R u53 Z2736 53),Z3831⟩,⟨⟨(R Z730 u11 11),(R (R Z6166 u64 64) u74 74),(R Z730 u11 11),(R Z730 u11 11)⟩,⟨Z1808,(R (R Z7228 u11 11) u94 94),Z1808,Z1808⟩,(R u121 Z2940 121),Z4303⟩,⟨⟨(R u53 Z1032 53),Z6680,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2083,(R Z7463 u80 80),Z2083,Z2083⟩,(R Z3234 u64 64),Z4700⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5399 u48 48) u112 112) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1310,(R Z6935 u80 80),Z1310,Z1310⟩,⟨(R Z2608 u122 122),(R Z7738 u94 94),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3641⟩,⟨⟨(R u4 Z352 4),(R (R Z5796 u48 48) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1570,(R Z7083 u74 74),Z1570,Z1570⟩,(R u53 Z2754 53),Z3877⟩,⟨⟨(R u65 Z845 65),Z6358,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1874 53),(R (R Z7248 u11 11) u94 94),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z3003 57),(R Z4376 u102 102)⟩,⟨⟨Z1103,(R (R Z6746 u70 70) u74 74),Z1103,Z1103⟩,⟨(R Z2212 u11 11),Z7510,(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),(R (R Z5005 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z5488 u48 48) u91 91) u112 112),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u32 Z1401 32),Z6973,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2662,(R Z7795 u64 64),Z2662,Z2662⟩,Z3727⟩,⟨⟨Z526,(R (R Z5842 u48 48) u112 112),Z526,Z526⟩,⟨(R u32 Z1612 32),(R Z7122 u74 74),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u53 Z2817 53),(R Z4114 u126 126)⟩,⟨⟨Z935,Z6471,Z935,Z935⟩,⟨Z2000,(R (R Z7291 u11 11) u64 64),Z2000,Z2000⟩,(R Z3073 u64 64),(R (R Z4525 u48 48) u112 112)⟩,⟨⟨Z1151,(R (R (R Z6792 u64 64) u70 70) u80 80),Z1151,Z1151⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R Z7596 u64 64) u94 94),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3375,(R Z5103 u102 102)⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),(R (R Z5567 u48 48) u112 112),(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨(R Z1471 u13 13),Z7009,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2707,(R Z7842 u64 64),Z2707,Z2707⟩,Z3786⟩,⟨⟨(R u68 Z592 68),(R (R Z6026 u64 64) u70 70),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1706,(R (R Z7166 u64 64) u74 74),Z1706,Z1706⟩,(R u57 Z2914 57),(R (R Z4228 u48 48) u112 112)⟩,⟨⟨(R u4 Z986 4),(R Z6561 u94 94),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2027,(R Z7432 u80 80),Z2027,Z2027⟩,(R Z3102 u122 122),(R (R (R Z4658 u48 48) u112 112) u120 120)⟩,⟨⟨Z1180,(R (R Z6842 u70 70) u94 94),Z1180,Z1180⟩,⟨Z2414,(R Z7642 u64 64),Z2414,Z2414⟩,Z3470,(R (R Z5201 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5325 u91 91) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1268 121),(R (R Z6900 u64 64) u74 74),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7691 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3595⟩,⟨⟨Z330,(R (R Z5704 u102 102) u120 120),Z330,Z330⟩,⟨(R u32 Z1557 32),(R (R Z7044 u11 11) u74 74),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u117 Z2740 117),Z3854⟩,⟨⟨(R u77 Z744 77),(R (R Z6194 u11 11) u94 94),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨(R Z1816 u100 100),(R Z7233 u11 11),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u121 Z2944 121),(R Z4314 u91 91)⟩,⟨⟨(R u117 Z1058 117),(R (R Z6714 u11 11) u70 70),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7474 u80 80),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3245,Z4907⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5417 u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z6940 u80 80),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨Z2613,(R (R Z7753 u64 64) u94 94),Z2613,Z2613⟩,Z3651⟩,⟨⟨(R u68 Z379 68),(R (R Z5801 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1594,(R Z7095 u74 74),Z1594,Z1594⟩,(R u53 Z2758 53),Z3881⟩,⟨⟨Z864,Z6377,Z864,Z864⟩,⟨(R u117 Z1913 117),(R Z7259 u11 11),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z3013 57),Z4398⟩,⟨⟨(R Z1125 u70 70),(R (R Z6752 u11 11) u70 70),(R Z1125 u70 70),(R Z1125 u70 70)⟩,⟨Z2224,Z7533,Z2224,Z2224⟩,Z3321,(R (R Z5039 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R (R Z5492 u48 48) u91 91) u112 112) u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1435,Z6980,Z1435,Z1435⟩,⟨Z2667,(R Z7802 u64 64),Z2667,Z2667⟩,Z3733⟩,⟨⟨(R Z543 u91 91),(R (R (R Z5847 u48 48) u112 112) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1620 32),(R (R Z7131 u74 74) u94 94),(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u53 Z2821 53),Z4134⟩,⟨⟨(R Z964 u91 91),(R Z6493 u94 94),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2005,(R Z7403 u80 80),Z2005,Z2005⟩,Z3084,(R (R Z4594 u48 48) u112 112)⟩,⟨⟨Z1158,(R Z6806 u70 70),Z1158,Z1158⟩,⟨(R u106 Z2271 106),Z7613,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3384,(R (R (R Z5131 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z5571 u48 48) u112 112),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R u77 Z1490 77),Z7014,(R u77 Z1490 77),(R u77 Z1490 77)⟩,(R (R Z2717 u100 100) u120 120),Z3792⟩,⟨⟨(R u78 (R u77 Z628 77) 78),Z6070,(R u78 (R u77 Z628 77) 78),(R u78 (R u77 Z628 77) 78)⟩,⟨(R Z1738 u42 42),(R (R Z7191 u11 11) u80 80),(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u57 Z2920 57),(R Z4240 u120 120)⟩,⟨⟨(R u68 Z999 68),Z6577,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2033,(R Z7438 u80 80),Z2033,Z2033⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4664 u48 48) u112 112)⟩,⟨⟨Z1186,(R Z6864 u70 70),Z1186,Z1186⟩,⟨Z2418,(R (R Z7651 u64 64) u94 94),Z2418,Z2418⟩,Z3493,(R Z5221 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5278 u48 48) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1211,(R (R Z6882 u64 64) u70 70),Z1211,Z1211⟩,⟨Z2444,Z7665,Z2444,Z2444⟩,Z3531⟩,⟨⟨Z281,(R (R (R Z5656 u48 48) u102 102) u112 112),Z281,Z281⟩,⟨Z1507,Z7022,Z1507,Z1507⟩,(R u53 Z2725 53),Z3806⟩,⟨⟨(R (R u77 Z651 77) u109 109),(R (R Z6112 u74 74) u80 80),(R (R u77 Z651 77) u109 109),(R (R u77 Z651 77) u109 109)⟩,⟨Z1787,(R (R Z7200 u11 11) u80 80),Z1787,Z1787⟩,(R u57 Z2928 57),(R Z4266 u102 102)⟩,⟨⟨(R u68 Z1010 68),Z6622,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2052 u48 48),(R (R Z7448 u80 80) u94 94),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R Z3180 u64 64),(R (R Z4670 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5359 u102 102) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1282 u91 91),(R Z6911 u11 11),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2576,Z7706,Z2576,Z2576⟩,Z3615⟩,⟨⟨(R u4 Z339 4),(R (R Z5732 u48 48) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1562 32),(R (R Z7050 u11 11) u74 74),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u117 Z2745 117),Z3862⟩,⟨⟨Z749,(R (R Z6310 u80 80) u94 94),Z749,Z749⟩,⟨(R u4 Z1831 4),(R Z7239 u11 11),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2951 57),(R (R (R Z4344 u48 48) u91 91) u112 112)⟩,⟨⟨(R u117 Z1069 117),(R (R (R Z6733 u70 70) u74 74) u80 80),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R (R Z7487 u64 64) u80 80),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,Z3258,Z4951⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5452 u91 91) u102 102) u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1363,Z6954,Z1363,Z1363⟩,⟨Z2645,(R (R Z7762 u64 64) u94 94),Z2645,Z2645⟩,Z3691⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5821 u48 48) u109 109) u112 112) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z7108 u74 74) u94 94),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u117 Z2786 117),(R (R Z3947 u48 48) u112 112)⟩,⟨⟨Z899,(R Z6446 u64 64),Z899,Z899⟩,⟨(R Z1948 u46 46),(R Z7280 u11 11),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z3028 121),(R (R (R Z4487 u48 48) u102 102) u112 112)⟩,⟨⟨Z1130,(R (R Z6762 u11 11) u70 70),Z1130,Z1130⟩,⟨Z2235,Z7554,Z2235,Z2235⟩,Z3341,(R Z5071 u126 126)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5535 u48 48) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1444 u91 91),(R Z6991 u64 64),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2677,Z7818,Z2677,Z2677⟩,Z3741⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5852 u48 48) u112 112) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1659,(R (R Z7151 u64 64) u74 74),Z1659,Z1659⟩,(R u117 Z2846 117),(R Z4174 u120 120)⟩,⟨⟨Z970,(R Z6534 u94 94),Z970,Z970⟩,⟨Z2016,(R Z7421 u80 80),Z2016,Z2016⟩,Z3095,(R (R (R Z4623 u48 48) u109 109) u112 112)⟩,⟨⟨Z1164,(R Z6823 u70 70),Z1164,Z1164⟩,⟨(R (R Z2318 u13 13) u46 46),(R Z7632 u64 64),(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,Z3413,(R (R (R Z5174 u48 48) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5294 u48 48) u112 112) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z6889 u74 74),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z7677 u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3575⟩,⟨⟨Z304,(R (R (R (R Z5680 u48 48) u102 102) u109 109) u112 112),Z304,Z304⟩,⟨(R u32 Z1515 32),(R Z7030 u64 64),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u53 Z2731 53),Z3828⟩,⟨⟨Z715,(R (R Z6130 u74 74) u94 94),Z715,Z715⟩,⟨Z1802,(R Z7213 u11 11),Z1802,Z1802⟩,(R u121 Z2937 121),(R (R Z4288 u48 48) u112 112)⟩,⟨⟨(R u68 Z1016 68),(R Z6669 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z7455 u80 80),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,Z3211,Z4690⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5395 u109 109) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1302,(R Z6932 u80 80),Z1302,Z1302⟩,⟨Z2599,(R Z7732 u64 64),Z2599,Z2599⟩,Z3633⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5736 u48 48) u112 112) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1566,(R (R Z7073 u74 74) u80 80),Z1566,Z1566⟩,(R u117 Z2751 117),Z3874⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z6346 u64 64) u80 80),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u4 Z1837 4),(R Z7245 u11 11),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z3000 57),(R Z4358 u91 91)⟩,⟨⟨Z1090,(R (R (R Z6738 u70 70) u74 74) u94 94),Z1090,Z1090⟩,⟨Z2191,Z7501,Z2191,Z2191⟩,Z3263,(R Z4975 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5479 u91 91) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1395 32),(R Z6970 u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2659,Z7782,Z2659,Z2659⟩,Z3721⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z5839 u48 48) u112 112) u120 120),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u32 Z1608 32),(R Z7116 u74 74),(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u53 Z2808 53),(R (R Z4094 u48 48) u112 112)⟩,⟨⟨Z913,(R Z6454 u94 94),Z913,Z913⟩,⟨Z1986,(R Z7285 u11 11),Z1986,Z1986⟩,Z3052,(R Z4502 u102 102)⟩,⟨⟨Z1137,(R (R Z6785 u70 70) u80 80),Z1137,Z1137⟩,⟨Z2241,Z7573,Z2241,Z2241⟩,Z3355,(R Z5086 u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5562 u109 109) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1449,(R Z6998 u94 94),Z1449,Z1449⟩,⟨Z2690,(R Z7832 u64 64),Z2690,Z2690⟩,Z3778⟩,⟨⟨(R u4 Z566 4),(R (R Z5970 u70 70) u80 80),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1698 65),(R Z7161 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2880 u64 64),Z4198⟩,⟨⟨(R u4 Z980 4),(R Z6545 u94 94),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2024,(R Z7426 u80 80),Z2024,Z2024⟩,(R Z3099 u122 122),(R (R Z4650 u48 48) u112 112)⟩,⟨⟨Z1177,(R (R Z6829 u70 70) u94 94),Z1177,Z1177⟩,⟨Z2401,Z7637,Z2401,Z2401⟩,Z3462,(R (R Z5188 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5308 u120 120) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1239 57),(R Z6894 u74 74),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7686 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3591⟩,⟨⟨Z327,(R (R (R (R Z5691 u48 48) u102 102) u112 112) u126 126),Z327,Z327⟩,⟨(R u32 Z1554 32),(R (R Z7039 u11 11) u74 74),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u117 Z2737 117),Z3833⟩,⟨⟨(R (R Z731 u11 11) u13 13),(R (R Z6168 u64 64) u74 74),(R (R Z731 u11 11) u13 13),(R (R Z731 u11 11) u13 13)⟩,⟨(R Z1813 u100 100),(R Z7229 u11 11),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z2941 121),(R Z4306 u126 126)⟩,⟨⟨(R u53 Z1038 53),(R Z6710 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2095 57),(R Z7465 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3235 u64 64),(R (R Z4714 u120 120) u126 126)⟩⟩,⟨⟨⟨Z35,(R (R Z5400 u48 48) u112 112),Z35,Z35⟩,⟨Z1311,(R (R Z6936 u80 80) u94 94),Z1311,Z1311⟩,⟨Z2609,(R Z7739 u94 94),Z2609,Z2609⟩,Z3642⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5798 u48 48) u112 112) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1571,(R Z7089 u74 74),Z1571,Z1571⟩,(R u53 Z2755 53),Z3878⟩,⟨⟨(R u65 Z849 65),(R Z6361 u94 94),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1879 53),(R (R Z7251 u11 11) u94 94),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z3010 57),(R Z4392 u109 109)⟩,⟨⟨Z1115,(R (R (R Z6747 u64 64) u70 70) u74 74),Z1115,Z1115⟩,⟨(R Z2215 u11 11),(R Z7511 u64 64),(R Z2215 u11 11),(R Z2215 u11 11)⟩,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R Z5022 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z5489 u48 48) u91 91) u112 112),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u32 Z1405 32),Z6974,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2663,(R Z7796 u64 64),Z2663,Z2663⟩,Z3729⟩,⟨⟨Z532,(R (R (R Z5843 u48 48) u112 112) u120 120),Z532,Z532⟩,⟨(R u32 Z1614 32),(R Z7126 u74 74),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u53 Z2818 53),Z4118⟩,⟨⟨Z940,(R Z6489 u64 64),Z940,Z940⟩,⟨Z2001,(R (R Z7292 u11 11) u64 64),Z2001,Z2001⟩,(R Z3074 u64 64),(R (R Z4526 u48 48) u112 112)⟩,⟨⟨Z1153,(R Z6800 u70 70),Z1153,Z1153⟩,⟨(R (R Z2265 u42 42) u48 48),Z7598,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,Z3376,(R (R Z5108 u48 48) u112 112)⟩⟩,⟨⟨⟨Z175,(R (R (R Z5568 u48 48) u112 112) u120 120),Z175,Z175⟩,⟨(R Z1473 u13 13),Z7010,(R Z1473 u13 13),(R Z1473 u13 13)⟩,(R (R Z2713 u100 100) u120 120),Z3787⟩,⟨⟨(R (R Z595 u74 74) u80 80),(R (R Z6028 u64 64) u70 70),(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,⟨Z1712,(R (R Z7172 u64 64) u74 74),Z1712,Z1712⟩,(R u57 Z2916 57),Z4230⟩,⟨⟨(R u4 Z987 4),(R (R Z6566 u64 64) u94 94),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2028,(R (R Z7433 u64 64) u80 80),Z2028,Z2028⟩,(R Z3104 u122 122),(R (R (R Z4659 u48 48) u112 112) u120 120)⟩,⟨⟨Z1181,(R (R (R Z6847 u64 64) u70 70) u94 94),Z1181,Z1181⟩,⟨Z2415,(R Z7643 u94 94),Z2415,Z2415⟩,Z3471,(R Z5206 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5333 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1270 121),(R (R Z6902 u11 11) u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7694 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3596⟩,⟨⟨Z332,(R (R Z5718 u48 48) u112 112),Z332,Z332⟩,⟨(R u32 Z1558 32),(R (R Z7045 u11 11) u74 74),(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u117 Z2741 117),Z3858⟩,⟨⟨(R u77 Z745 77),(R Z6202 u11 11),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u4 Z1822 4),(R Z7235 u11 11),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R (R u121 Z2945 121) u122 122),(R (R Z4322 u91 91) u102 102)⟩,⟨⟨(R u117 Z1059 117),(R (R Z6716 u70 70) u80 80),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 Z2123 121),(R Z7477 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3246,(R Z4919 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5419 u91 91) u102 102),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z6944 u80 80),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2623,(R Z7754 u94 94),Z2623,Z2623⟩,Z3675⟩,⟨⟨(R (R Z384 u70 70) u80 80),(R (R (R Z5817 u48 48) u109 109) u112 112),(R (R Z384 u70 70) u80 80),(R (R Z384 u70 70) u80 80)⟩,⟨Z1595,(R Z7096 u74 74),Z1595,Z1595⟩,(R u53 Z2760 53),Z3882⟩,⟨⟨Z882,Z6379,Z882,Z882⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z7264 u11 11) u64 64),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,(R u57 Z3014 57),Z4402⟩,⟨⟨(R (R Z1126 u70 70) u94 94),(R (R Z6753 u11 11) u70 70),(R (R Z1126 u70 70) u94 94),(R (R Z1126 u70 70) u94 94)⟩,⟨Z2225,Z7540,Z2225,Z2225⟩,Z3323,(R (R (R Z5040 u48 48) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z5493 u48 48) u91 91) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1436,(R Z6981 u64 64),Z1436,Z1436⟩,⟨Z2668,Z7805,Z2668,Z2668⟩,Z3735⟩,⟨⟨(R Z544 u91 91),(R (R (R (R Z5848 u48 48) u112 112) u120 120) u126 126),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1623 32),(R (R Z7134 u74 74) u94 94),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2822 53),(R Z4142 u102 102)⟩,⟨⟨Z966,(R Z6494 u94 94),Z966,Z966⟩,⟨Z2008,(R Z7405 u80 80),Z2008,Z2008⟩,Z3085,(R (R Z4596 u48 48) u112 112)⟩,⟨⟨Z1160,(R Z6812 u70 70),Z1160,Z1160⟩,⟨(R u106 Z2272 106),(R Z7617 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3385,(R (R Z5141 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z5582 u120 120) u126 126),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨(R Z1495 u94 94),(R Z7015 u64 64),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R (R Z2718 u100 100) u120 120),Z3797⟩,⟨⟨(R u78 (R u77 Z631 77) 78),Z6077,(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨(R u106 Z1746 106),(R (R (R Z7192 u11 11) u80 80) u94 94),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u57 Z2921 57),Z4242⟩,⟨⟨(R u68 Z1002 68),(R Z6598 u64 64),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2036,(R Z7442 u80 80),Z2036,Z2036⟩,(R u57 (R u53 Z3123 53) 57),(R (R (R Z4665 u48 48) u112 112) u126 126)⟩,⟨⟨(R u32 Z1191 32),(R Z6869 u70 70),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2419,Z7654,Z2419,Z2419⟩,Z3495,(R (R Z5228 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5285 u48 48) u109 109) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1229 u96 96),(R (R Z6883 u64 64) u70 70),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2445,(R Z7666 u64 64),Z2445,Z2445⟩,Z3540⟩,⟨⟨Z301,(R (R Z5659 u102 102) u120 120),Z301,Z301⟩,⟨Z1509,Z7025,Z1509,Z1509⟩,(R u53 Z2726 53),Z3823⟩,⟨⟨Z705,(R Z6114 u74 74),Z705,Z705⟩,⟨Z1789,(R (R (R Z7201 u11 11) u64 64) u80 80),Z1789,Z1789⟩,(R u57 Z2929 57),(R (R Z4285 u48 48) u112 112)⟩,⟨⟨(R u68 Z1012 68),(R Z6626 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2055 u48 48),(R (R Z7450 u80 80) u94 94),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R (R Z3181 u46 46) u64 64),(R (R Z4672 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5366 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1288,(R Z6912 u11 11),Z1288,Z1288⟩,⟨Z2581,(R Z7711 u64 64),Z2581,Z2581⟩,Z3617⟩,⟨⟨(R u4 Z340 4),(R (R Z5733 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1563 32),(R (R Z7051 u11 11) u74 74),(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R u117 Z2747 117),Z3866⟩,⟨⟨Z750,(R Z6318 u80 80),Z750,Z750⟩,⟨(R u4 Z1833 4),(R Z7240 u11 11),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2953 57),(R Z4352 u91 91)⟩,⟨⟨Z1076,(R (R Z6734 u70 70) u74 74),Z1076,Z1076⟩,⟨(R u110 (R u106 Z2173 106) 110),(R (R Z7488 u64 64) u80 80),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,Z3259,(R (R Z4954 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5457 u48 48) u91 91) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1364 u11 11),(R Z6958 u64 64),(R Z1364 u11 11),(R Z1364 u11 11)⟩,⟨Z2646,(R (R Z7767 u64 64) u94 94),Z2646,Z2646⟩,Z3692⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5822 u48 48) u109 109) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1603 u96 96),(R Z7110 u74 74),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R (R (R Z2805 u102 102) u120 120) u126 126),Z4060⟩,⟨⟨Z901,(R Z6448 u64 64),Z901,Z901⟩,⟨Z1977,(R Z7281 u11 11),Z1977,Z1977⟩,(R u121 Z3036 121),(R (R (R Z4488 u48 48) u102 102) u112 112)⟩,⟨⟨Z1132,(R (R Z6779 u70 70) u80 80),Z1132,Z1132⟩,⟨Z2236,(R Z7556 u64 64),Z2236,Z2236⟩,Z3351,Z5072⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5552 u48 48) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z6992 u94 94),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2678,Z7820,Z2678,Z2678⟩,Z3750⟩,⟨⟨(R u4 Z561 4),Z5854,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u1 Z1663 1),(R Z7152 u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2847 117),(R Z4182 u126 126)⟩,⟨⟨(R u4 Z973 4),(R Z6537 u94 94),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2018,(R Z7423 u80 80),Z2018,Z2018⟩,Z3096,(R (R (R Z4624 u48 48) u109 109) u112 112)⟩,⟨⟨Z1165,(R Z6824 u70 70),Z1165,Z1165⟩,⟨(R (R Z2319 u13 13) u46 46),(R Z7633 u94 94),(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,Z3415,(R (R Z5175 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5295 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z6890 u74 74),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R Z2449 u109 109) u112 112),Z7679,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3577⟩,⟨⟨Z306,(R (R (R Z5687 u48 48) u102 102) u112 112),Z306,Z306⟩,⟨Z1518,(R Z7035 u64 64),Z1518,Z1518⟩,(R u53 Z2732 53),Z3829⟩,⟨⟨Z725,(R Z6138 u74 74),Z725,Z725⟩,⟨Z1803,(R (R Z7226 u11 11) u64 64),Z1803,Z1803⟩,(R u121 Z2938 121),Z4291⟩,⟨⟨Z1023,(R Z6670 u64 64),Z1023,Z1023⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R Z7460 u64 64) u80 80),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,(R Z3232 u64 64),(R Z4694 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5397 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1305,(R Z6933 u80 80),Z1305,Z1305⟩,⟨Z2602,(R Z7735 u94 94),Z2602,Z2602⟩,Z3635⟩,⟨⟨(R u4 Z347 4),(R (R Z5737 u48 48) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1567,(R (R Z7076 u74 74) u80 80),Z1567,Z1567⟩,(R u117 Z2752 117),Z3875⟩,⟨⟨(R u1 Z814 1),(R (R Z6348 u64 64) u80 80),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),(R Z7246 u11 11),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z3001 57),(R Z4359 u91 91)⟩,⟨⟨Z1093,(R (R Z6740 u70 70) u74 74),Z1093,Z1093⟩,⟨Z2194,(R Z7502 u94 94),Z2194,Z2194⟩,(R (R (R Z3311 u112 112) u120 120) u126 126),(R Z4977 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R (R Z5481 u48 48) u91 91) u109 109) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1398,Z6971,Z1398,Z1398⟩,⟨Z2660,Z7785,Z2660,Z2660⟩,Z3725⟩,⟨⟨(R Z464 u42 42),(R (R Z5840 u48 48) u112 112),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u32 Z1609 32),(R (R Z7117 u64 64) u74 74),(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u53 Z2809 53),Z4104⟩,⟨⟨Z914,Z6462,Z914,Z914⟩,⟨Z1995,(R (R Z7286 u11 11) u64 64),Z1995,Z1995⟩,Z3068,(R Z4504 u102 102)⟩,⟨⟨Z1143,(R (R Z6787 u70 70) u80 80),Z1143,Z1143⟩,⟨Z2242,Z7576,Z2242,Z2242⟩,Z3359,Z5087⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5564 u109 109) u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1469,(R (R Z7000 u64 64) u94 94),Z1469,Z1469⟩,⟨Z2694,(R Z7836 u64 64),Z2694,Z2694⟩,Z3780⟩,⟨⟨(R u68 Z580 68),(R (R Z5989 u70 70) u94 94),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1700 65),(R (R Z7162 u64 64) u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2881 u64 64),(R Z4206 u102 102)⟩,⟨⟨(R u4 Z982 4),(R Z6549 u94 94),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2025,(R Z7428 u80 80),Z2025,Z2025⟩,(R Z3100 u122 122),(R (R Z4654 u48 48) u112 112)⟩,⟨⟨Z1178,(R Z6833 u70 70),Z1178,Z1178⟩,⟨Z2412,Z7640,Z2412,Z2412⟩,Z3467,(R Z5189 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5309 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1242 57),(R Z6895 u74 74),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7687 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3593⟩,⟨⟨Z328,(R (R (R Z5692 u48 48) u102 102) u112 112),Z328,Z328⟩,⟨(R u32 Z1555 32),(R (R Z7041 u11 11) u74 74),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u117 Z2738 117),Z3835⟩,⟨⟨(R u77 Z742 77),(R Z6190 u11 11),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R Z1814 u100 100),(R Z7230 u11 11),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2942 121),Z4310⟩,⟨⟨(R u117 Z1053 117),(R Z6712 u64 64),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7466 u80 80),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3237,(R Z4718 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5401 u48 48) u112 112) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1316,(R Z6938 u80 80),Z1316,Z1316⟩,⟨(R Z2610 u122 122),(R (R Z7740 u64 64) u94 94),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3644⟩,⟨⟨(R u68 Z366 68),(R (R Z5799 u48 48) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1572,(R Z7090 u74 74),Z1572,Z1572⟩,(R u53 Z2756 53),Z3879⟩,⟨⟨(R u65 Z851 65),(R Z6362 u94 94),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1885 53),(R (R Z7254 u11 11) u94 94),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z3011 57),(R (R Z4394 u48 48) u112 112)⟩,⟨⟨(R (R Z1123 u70 70) u94 94),(R (R (R Z6749 u11 11) u70 70) u80 80),(R (R Z1123 u70 70) u94 94),(R (R Z1123 u70 70) u94 94)⟩,⟨Z2220,Z7520,Z2220,Z2220⟩,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),(R (R (R Z5029 u48 48) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R (R Z5490 u48 48) u91 91) u112 112) u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u32 Z1407 32),Z6976,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2665,Z7797,Z2665,Z2665⟩,Z3730⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5845 u48 48) u112 112) u126 126),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1617 32),(R (R Z7127 u64 64) u74 74),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u53 Z2819 53),Z4122⟩,⟨⟨Z942,(R Z6490 u64 64),Z942,Z942⟩,⟨Z2003,(R Z7398 u80 80),Z2003,Z2003⟩,(R Z3075 u64 64),(R (R Z4527 u48 48) u112 112)⟩,⟨⟨Z1155,(R Z6801 u70 70),Z1155,Z1155⟩,⟨(R Z2266 u42 42),(R Z7604 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3380,(R Z5111 u120 120)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5569 u48 48) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1484,Z7011,Z1484,Z1484⟩,(R (R Z2715 u100 100) u120 120),Z3789⟩,⟨⟨(R u78 (R u77 Z626 77) 78),Z6054,(R u78 (R u77 Z626 77) 78),(R u78 (R u77 Z626 77) 78)⟩,⟨(R Z1734 u42 42),(R (R Z7189 u11 11) u80 80),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u57 Z2917 57),Z4234⟩,⟨⟨(R u4 Z989 4),(R (R Z6568 u64 64) u94 94),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2029,(R (R Z7434 u80 80) u94 94),Z2029,Z2029⟩,(R u57 (R u53 Z3110 53) 57),(R (R (R Z4660 u48 48) u112 112) u120 120)⟩,⟨⟨Z1182,(R (R Z6862 u64 64) u70 70),Z1182,Z1182⟩,⟨Z2416,(R Z7644 u94 94),Z2416,Z2416⟩,Z3472,(R (R (R Z5215 u48 48) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5338 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 Z1271 121),(R Z6905 u11 11),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7695 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3601⟩,⟨⟨Z333,(R (R (R Z5725 u48 48) u109 109) u112 112),Z333,Z333⟩,⟨(R u32 Z1559 32),(R (R Z7046 u11 11) u74 74),(R u32 Z1559 32),(R u32 Z1559 32)⟩,(R u117 Z2742 117),Z3859⟩,⟨⟨(R u77 Z746 77),(R Z6302 u80 80),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R u4 Z1825 4),(R Z7236 u11 11),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2947 57),(R Z4328 u91 91)⟩,⟨⟨(R u117 Z1062 117),(R Z6719 u70 70),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2125 121),(R (R Z7478 u64 64) u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3247,(R (R Z4930 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5424 u48 48) u91 91) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R Z6945 u64 64) u80 80),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨Z2634,(R Z7757 u94 94),Z2634,Z2634⟩,Z3680⟩,⟨⟨Z387,(R (R (R Z5818 u48 48) u109 109) u112 112),Z387,Z387⟩,⟨Z1599,(R Z7101 u74 74),Z1599,Z1599⟩,(R u53 Z2761 53),Z3883⟩,⟨⟨Z885,(R Z6409 u94 94),Z885,Z885⟩,⟨Z1931,(R (R Z7271 u11 11) u64 64),Z1931,Z1931⟩,(R u57 Z3015 57),(R Z4406 u120 120)⟩,⟨⟨(R (R Z1127 u70 70) u94 94),(R (R Z6755 u11 11) u70 70),(R (R Z1127 u70 70) u94 94),(R (R Z1127 u70 70) u94 94)⟩,⟨Z2230,(R Z7545 u64 64),Z2230,Z2230⟩,Z3331,(R (R Z5041 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5508 u91 91) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6982 u94 94),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2671,Z7806,Z2671,Z2671⟩,Z3737⟩,⟨⟨(R Z545 u91 91),(R (R (R Z5849 u48 48) u112 112) u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z7135 u74 74) u94 94),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u117 Z2843 117),(R Z4144 u102 102)⟩,⟨⟨(R Z967 u91 91),Z6502,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2009,(R Z7409 u80 80),Z2009,Z2009⟩,Z3086,(R Z4606 u120 120)⟩,⟨⟨Z1161,(R Z6818 u70 70),Z1161,Z1161⟩,⟨(R u106 Z2284 106),Z7620,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3386,(R (R Z5158 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z5583 u120 120),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1501 32),Z7016,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u53 Z2721 53),Z3799⟩,⟨⟨(R u78 (R u77 Z633 77) 78),(R Z6098 u64 64),(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z7194 u11 11) u80 80),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u57 Z2922 57),(R Z4246 u126 126)⟩,⟨⟨(R u68 Z1004 68),Z6602,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2040,(R (R Z7443 u64 64) u80 80),Z2040,Z2040⟩,(R u121 (R u117 Z3142 117) 121),(R (R (R Z4666 u48 48) u112 112) u126 126)⟩,⟨⟨Z1195,(R Z6871 u70 70),Z1195,Z1195⟩,⟨Z2420,(R Z7659 u64 64),Z2420,Z2420⟩,Z3498,Z5234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5292 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z6884 u11 11) u74 74),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2446,Z7673,Z2446,Z2446⟩,Z3566⟩,⟨⟨Z302,(R (R (R Z5673 u48 48) u102 102) u112 112),Z302,Z302⟩,⟨(R u32 Z1511 32),(R Z7026 u64 64),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u53 Z2728 53),Z3826⟩,⟨⟨Z713,(R Z6126 u74 74),Z713,Z713⟩,⟨Z1790,(R Z7204 u11 11),Z1790,Z1790⟩,(R u121 Z2935 121),(R (R Z4286 u48 48) u112 112)⟩,⟨⟨(R u68 Z1013 68),(R Z6650 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),(R (R Z7451 u80 80) u94 94),(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120)⟩,(R (R Z3182 u46 46) u64 64),(R Z4678 u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5383 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1299,(R Z6915 u11 11),Z1299,Z1299⟩,⟨Z2585,(R Z7722 u64 64),Z2585,Z2585⟩,Z3619⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5734 u48 48) u112 112) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1564,(R (R Z7070 u74 74) u80 80),Z1564,Z1564⟩,(R u117 Z2748 117),Z3868⟩,⟨⟨(R u32 Z764 32),(R Z6326 u80 80),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u4 Z1834 4),(R Z7242 u11 11),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2955 57),(R (R Z4354 u91 91) u120 120)⟩,⟨⟨Z1087,(R (R Z6736 u70 70) u74 74),Z1087,Z1087⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z7495,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,Z3260,(R (R (R Z4959 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5462 u91 91) u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1367 u11 11),Z6959,(R Z1367 u11 11),(R Z1367 u11 11)⟩,⟨Z2648,(R (R Z7768 u64 64) u94 94),Z2648,Z2648⟩,Z3718⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z5837 u109 109) u126 126),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z7112 u74 74),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,Z2806,(R Z4064 u91 91)⟩,⟨⟨Z908,Z6450,Z908,Z908⟩,⟨Z1982,(R (R Z7282 u11 11) u64 64),Z1982,Z1982⟩,(R u121 Z3037 121),(R Z4490 u102 102)⟩,⟨⟨Z1134,(R (R Z6781 u70 70) u80 80),Z1134,Z1134⟩,⟨Z2238,Z7567,Z2238,Z2238⟩,Z3352,Z5074⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5555 u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1446 u96 96),(R Z6993 u94 94),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2679,(R Z7822 u64 64),Z2679,Z2679⟩,Z3756⟩,⟨⟨(R u4 Z563 4),(R Z5859 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1689 65),(R Z7153 u74 74),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2848 117),Z4186⟩,⟨⟨(R u4 Z976 4),(R Z6538 u94 94),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2021,(R (R Z7424 u80 80) u94 94),Z2021,Z2021⟩,Z3097,(R (R Z4634 u109 109) u120 120)⟩,⟨⟨Z1172,(R Z6827 u70 70),Z1172,Z1172⟩,⟨(R (R Z2320 u13 13) u46 46),Z7634,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,Z3417,(R (R (R Z5176 u48 48) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5296 u48 48) u112 112) u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z6891 u74 74) u94 94),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R Z2450 u109 109) u112 112),Z7680,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3579⟩,⟨⟨Z315,(R (R (R (R Z5689 u48 48) u102 102) u112 112) u120 120),Z315,Z315⟩,⟨(R Z1525 u14 14),(R Z7036 u64 64),(R Z1525 u14 14),(R Z1525 u14 14)⟩,(R u53 Z2735 53),Z3830⟩,⟨⟨(R (R Z728 u11 11) u13 13),(R Z6160 u74 74),(R (R Z728 u11 11) u13 13),(R (R Z728 u11 11) u13 13)⟩,⟨Z1805,(R Z7227 u11 11),Z1805,Z1805⟩,(R u121 Z2939 121),Z4302⟩,⟨⟨(R u53 Z1027 53),(R Z6672 u64 64),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R Z7462 u80 80),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120)⟩,(R Z3233 u64 64),(R Z4696 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5398 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1308,(R Z6934 u80 80),Z1308,Z1308⟩,⟨(R Z2607 u122 122),(R Z7736 u94 94),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3637⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5789 u48 48) u109 109) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1569,(R (R (R Z7081 u64 64) u74 74) u80 80),Z1569,Z1569⟩,Z2753,Z3876⟩,⟨⟨(R u65 Z840 65),Z6354,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R (R Z7247 u11 11) u64 64),Z1871,Z1871⟩,(R u57 Z3002 57),(R Z4360 u91 91)⟩,⟨⟨Z1098,(R (R Z6742 u70 70) u74 74),Z1098,Z1098⟩,⟨Z2210,Z7506,Z2210,Z2210⟩,(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z4995 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z5486 u91 91) u109 109) u126 126),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u32 Z1400 32),(R Z6972 u94 94),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2661,(R Z7786 u64 64),Z2661,Z2661⟩,Z3726⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R (R Z5841 u48 48) u112 112) u126 126),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u32 Z1611 32),(R Z7120 u74 74),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u53 Z2810 53),(R Z4106 u120 120)⟩,⟨⟨Z917,Z6469,Z917,Z917⟩,⟨Z1998,(R Z7290 u11 11),Z1998,Z1998⟩,Z3072,(R (R Z4506 u102 102) u126 126)⟩,⟨⟨Z1146,(R (R Z6791 u70 70) u80 80),Z1146,Z1146⟩,⟨(R (R Z2263 u42 42) u48 48),Z7586,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,Z3373,(R (R (R Z5095 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5566 u48 48) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1470 u13 13),(R Z7008 u64 64),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2701,(R Z7841 u64 64),Z2701,Z2701⟩,Z3784⟩,⟨⟨(R u68 Z581 68),(R Z5998 u70 70),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1703 65),(R Z7165 u74 74),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2883 u64 64),(R (R Z4226 u48 48) u112 112)⟩,⟨⟨(R u4 Z984 4),(R Z6557 u94 94),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2026,(R Z7429 u80 80),Z2026,Z2026⟩,(R Z3101 u122 122),(R (R Z4656 u48 48) u112 112)⟩,⟨⟨Z1179,(R (R Z6838 u64 64) u70 70),Z1179,Z1179⟩,⟨Z2413,Z7641,Z2413,Z2413⟩,Z3469,(R Z5196 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1248 57),(R Z6899 u74 74),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7688 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3594⟩,⟨⟨Z329,(R (R Z5696 u102 102) u126 126),Z329,Z329⟩,⟨(R u32 Z1556 32),(R (R Z7042 u11 11) u74 74),(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u117 Z2739 117),Z3837⟩,⟨⟨(R u77 Z743 77),(R (R Z6193 u11 11) u94 94),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R Z1815 u100 100),(R Z7232 u11 11),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z2943 121),Z4312⟩,⟨⟨(R u117 Z1056 117),(R (R Z6713 u70 70) u74 74),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z7467 u64 64) u80 80),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3244,(R Z4730 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5402 u48 48) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z6939 u80 80),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R Z2611 u122 122),(R (R Z7747 u64 64) u94 94),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3647⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5800 u48 48) u112 112) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1593,(R (R Z7094 u64 64) u74 74),Z1593,Z1593⟩,(R u53 Z2757 53),Z3880⟩,⟨⟨Z859,Z6370,Z859,Z859⟩,⟨(R u117 Z1909 117),(R (R (R Z7256 u11 11) u64 64) u94 94),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z3012 57),(R (R Z4396 u48 48) u112 112)⟩,⟨⟨(R Z1124 u94 94),(R (R Z6750 u11 11) u70 70),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2222,(R (R Z7530 u64 64) u94 94),Z2222,Z2222⟩,Z3317,(R (R (R Z5038 u48 48) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5491 u48 48) u91 91) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u32 Z1412 32),Z6977,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2666,Z7800,Z2666,Z2666⟩,Z3732⟩,⟨⟨Z541,(R (R Z5846 u48 48) u112 112),Z541,Z541⟩,⟨(R u32 Z1618 32),(R (R Z7129 u74 74) u94 94),(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u53 Z2820 53),Z4124⟩,⟨⟨Z956,(R Z6492 u64 64),Z956,Z956⟩,⟨Z2004,(R Z7400 u80 80),Z2004,Z2004⟩,Z3083,(R (R Z4528 u48 48) u112 112)⟩,⟨⟨Z1157,(R (R Z6805 u64 64) u70 70),Z1157,Z1157⟩,⟨(R (R Z2268 u42 42) u48 48),Z7606,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3382,(R Z5113 u126 126)⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),(R (R (R Z5570 u48 48) u112 112) u126 126),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R u77 Z1485 77),Z7013,(R u77 Z1485 77),(R u77 Z1485 77)⟩,(R Z2716 u100 100),Z3791⟩,⟨⟨(R u78 (R u77 Z627 77) 78),(R Z6061 u94 94),(R u78 (R u77 Z627 77) 78),(R u78 (R u77 Z627 77) 78)⟩,⟨(R Z1736 u42 42),(R (R Z7190 u11 11) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u57 Z2918 57),(R Z4238 u120 120)⟩,⟨⟨(R u4 Z990 4),Z6570,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2030,(R Z7435 u80 80),Z2030,Z2030⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4662 u48 48) u112 112)⟩,⟨⟨(R u32 Z1184 32),(R Z6863 u70 70),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2417,(R Z7649 u94 94),Z2417,Z2417⟩,Z3489,(R (R Z5220 u91 91) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5339,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1279 121),(R Z6906 u11 11),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7696 u64 64) u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3613⟩,⟨⟨Z334,(R (R Z5728 u109 109) u120 120),Z334,Z334⟩,⟨(R u32 Z1560 32),(R (R Z7047 u11 11) u74 74),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u117 Z2743 117),Z3860⟩,⟨⟨(R u77 Z747 77),(R Z6306 u80 80),(R u77 Z747 77),(R u77 Z747 77)⟩,⟨(R u4 Z1827 4),(R (R Z7237 u11 11) u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2948 57),(R (R (R Z4342 u48 48) u91 91) u112 112)⟩,⟨⟨(R u117 Z1064 117),(R Z6725 u70 70),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z7481 u80 80),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,Z3256,Z4936⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5429 u91 91) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),Z6947,(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨Z2635,(R (R Z7758 u64 64) u94 94),Z2635,Z2635⟩,Z3684⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z5819 u48 48) u109 109) u112 112) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z7102 u74 74),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u53 Z2762 53),Z3884⟩,⟨⟨Z888,Z6418,Z888,Z888⟩,⟨Z1937,(R Z7273 u11 11),Z1937,Z1937⟩,(R u121 Z3026 121),(R (R (R Z4485 u48 48) u102 102) u112 112)⟩,⟨⟨(R (R Z1128 u70 70) u94 94),(R (R Z6758 u11 11) u70 70),(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,⟨Z2233,Z7546,Z2233,Z2233⟩,Z3337,(R (R Z5066 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5525 u48 48) u102 102) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1442 u91 91) u96 96),Z6984,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2673,(R Z7807 u64 64),Z2673,Z2673⟩,Z3738⟩,⟨⟨Z546,(R (R (R Z5850 u48 48) u112 112) u126 126),Z546,Z546⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R (R Z7136 u64 64) u74 74) u94 94),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,(R u117 Z2844 117),(R (R Z4162 u48 48) u112 112)⟩,⟨⟨(R Z968 u91 91),(R Z6530 u64 64),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2010,(R (R Z7410 u64 64) u80 80),Z2010,Z2010⟩,Z3087,(R (R (R Z4621 u48 48) u109 109) u112 112)⟩,⟨⟨Z1162,(R (R Z6819 u70 70) u94 94),Z1162,Z1162⟩,⟨(R (R Z2293 u100 100) u112 112),(R Z7622 u64 64),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,Z3390,(R (R (R Z5165 u48 48) u109 109) u112 112)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z5584 u126 126),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1502 32),Z7017,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u53 Z2722 53),Z3801⟩,⟨⟨(R u77 Z637 77),(R Z6100 u64 64),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1765,(R (R Z7196 u11 11) u80 80),Z1765,Z1765⟩,(R u57 Z2926 57),Z4250⟩,⟨⟨(R u68 Z1006 68),Z6606,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2042,(R (R Z7444 u80 80) u94 94),Z2042,Z2042⟩,(R u121 (R u117 Z3149 117) 121),(R (R (R Z4667 u48 48) u112 112) u126 126)⟩,⟨⟨(R u32 Z1197 32),(R (R Z6873 u64 64) u70 70),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2421,Z7661,Z2421,Z2421⟩,Z3500,(R (R (R Z5251 u48 48) u102 102) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19839 ok19839)
