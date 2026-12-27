import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s30737 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112159246352412) (lf 999903580947726358) (lf 90117)) (node (lf 55528894341157) (lf 981902372551442460) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 8456405046) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735087) (lf 936852083230507068) (lf 8523735087) (lf 8523735087))) (node (node (lf 1253521) (lf 981880385204600878) (lf 1044956070567280672) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 918821191039942686) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920481182758551566) (lf 981896877409255500) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523800663) (lf 999881590043754508) (lf 8523800663) (lf 8523800663))) (node (node (lf 1204243) (lf 112159112200268) (lf 990900781484392496) (lf 1204243)) (node (lf 134702322458773) (lf 8456405036) (lf 134702322458773) (lf 134702322458773)) (node (lf 103971162662587912732344344) (lf 125352782266468) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3522851) (lf 999881590177972238) (lf 3522851) (lf 3522851))) (node (node (lf 14698373279) (lf 95660598984732) (lf 14698373279) (lf 14698373279)) (node (lf 69823216705567) (lf 1026916380605972526) (lf 69823216705567) (lf 69823216705567)) (node (lf 135805324288199) (lf 1044959918186889238) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391835) (lf 7969786154746709934100) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138823) (lf 810734797835190279) (lf 6789149504627947126816) (lf 1138823)) (node (lf 88859811120685952419553286) (lf 126452293746716) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399365) (lf 126451891093558) (lf 14027399365) (lf 14027399365)) (node (lf 1908913) (lf 1022425980218163268) (lf 1908913) (lf 1908913))) (node (node (lf 1400971) (lf 98965106884660) (lf 999903581887250468) (lf 1400971)) (node (lf 105015105904783) (lf 86869472444446) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107603027) (lf 119855223881806) (lf 6107603027) (lf 6107603027)) (node (lf 208914994790460) (lf 990883186882166796) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 83418980732527781374738436) (lf 6443139077) (lf 8560172056890246201400) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855654) (lf 810743594062610478) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832853195) (lf 1022431474018287628) (lf 14832853195) (lf 14832853195)) (node (lf 3211569) (lf 7010555459613533536270) (lf 3211569) (lf 3211569))) (node (node (lf 10478020867438799912972) (lf 95663149137948) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1564849) (lf 8412553066105004310580) (lf 1564849) (lf 1564849)) (node (lf 66527500738601) (lf 1022408385884373028) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457383) (lf 7231979442191768993812) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1351813) (lf 95666571690028) (lf 990893083829141536) (lf 1351813)) (node (lf 7046766629) (lf 6862972508620426952734) (lf 7046766629) (lf 7046766629)) (node (lf 14698504387) (lf 1026922976333430842) (lf 14698504387) (lf 14698504387)) (node (lf 2007251) (lf 1044959922616074328) (lf 2007251) (lf 2007251))) (node (node (lf 81605370651179753903570950) (lf 9060335670) (lf 8560118003799113007142) (lf 81605370651179753903570950)) (node (lf 1450153) (lf 98962489376812) (lf 1450153) (lf 1450153)) (node (lf 102762974708232082422267924) (lf 126450683084884) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3178761) (lf 990895281510252556) (lf 3178761) (lf 3178761))) (node (node (lf 118208171548823) (lf 1035947767908483079) (lf 999913479102660668) (lf 118208171548823)) (node (lf 11584834534455804051498) (lf 837765194645454894) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 193520556769360) (lf 120955809325070) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195197) (lf 990900779202691086) (lf 3195197) (lf 3195197))) (node (node (lf 122606352326799) (lf 102258474139676) (lf 122606352326799) (lf 122606352326799)) (node (lf 13624713411) (lf 963869282746941492) (lf 13624713411) (lf 13624713411)) (node (lf 909355) (lf 1022425978204897318) (lf 909355) (lf 909355)) (node (lf 3424633) (lf 6936696430122569564182) (lf 3424633) (lf 3424633)))) (node (node (node (lf 204817) (lf 126450682658821) (lf 7674728328156437577760) (lf 204817)) (node (lf 3154485291) (lf 86866653528094) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301325) (lf 1035930176930496570) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121131093) (lf 990869992742436876) (lf 8121131093) (lf 8121131093))) (node (node (lf 3288473613) (lf 102259816349703) (lf 6936804530807277813808) (lf 3288473613)) (node (lf 33538930286613) (lf 102261024309292) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631495) (lf 1035945570495938646) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293461) (lf 999917873928011788) (lf 3293461) (lf 3293461))) (node (node (lf 5972959257) (lf 126451891093509) (lf 990900782826569796) (lf 5972959257)) (node (lf 33539064438813) (lf 1026916379263664174) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598678076771388835266596) (lf 124809469132820) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342663) (lf 7010483405318030360596) (lf 3342663) (lf 3342663))) (node (node (lf 10625756950164884619280) (lf 102263037575196) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412634141899923931268) (lf 102262634922038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224444023323630321834) (lf 1022420481854636088) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3506559) (lf 6936768487716607623190) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548871) (lf 119855827861532) (lf 990900779739562006) (lf 548871)) (node (lf 125906229436579) (lf 119853210615836) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286983) (lf 119853210615862) (lf 5973286983) (lf 5973286983)) (node (lf 16040911023) (lf 120958896332860) (lf 16040911023) (lf 16040911023))) (node (node (lf 1646745) (lf 95665967710213) (lf 6936768495413189017636) (lf 1646745)) (node (lf 34637904994319) (lf 86869472296990) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412361) (lf 1035940072937799756) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986667575) (lf 7010483400919983849484) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 9060384846) (lf 999917876343930928) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 117656200593452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374549144) (lf 1022398488668962828) (lf 119311374549144) (lf 119311374549144)) (node (lf 3260709) (lf 6936696425724523053070) (lf 3260709) (lf 3260709))) (node (node (lf 119857371824266) (lf 112155286667292) (lf 119857371824266) (lf 119857371824266)) (node (lf 69823216607263) (lf 837768490630168628) (lf 69823216607263) (lf 69823216607263)) (node (lf 135805189808295) (lf 1022418281220735008) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375457) (lf 7010591491709087449108) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335435) (lf 918821194462494750) (lf 990883188224344096) (lf 1335435)) (node (lf 783718705347707014) (lf 86865042833438) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638077641) (lf 918836584202731578) (lf 15638077641) (lf 15638077641)) (node (lf 974965) (lf 1022435875957178438) (lf 974965) (lf 974965))) (node (node (lf 80999653353768227677749252) (lf 1035926879268028468) (lf 990910676283883556) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 1035914784170360862) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151171) (lf 126451891093582) (lf 5839151171) (lf 5839151171)) (node (lf 210015244697710) (lf 7010555458514021908492) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 810731505810817156) (lf 8926462036) (lf 999917876880801848) (lf 810731505810817156)) (node (lf 66524279136309) (lf 837765192095285294) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832845004) (lf 124809469067276) (lf 14832845004) (lf 14832845004)) (node (lf 3391797) (lf 999895883829346318) (lf 3391797) (lf 3391797))) (node (node (lf 34636831121423) (lf 95665967710236) (lf 34636831121423) (lf 34636831121423)) (node (lf 1548473) (lf 918833285667848244) (lf 1548473) (lf 1548473)) (node (lf 15638257893) (lf 1022420480512458788) (lf 15638257893) (lf 15638257893)) (node (lf 3309929) (lf 8560145015501272629268) (lf 3309929) (lf 3309929)))) (node (node (node (lf 188423) (lf 8925921324) (lf 7674692299359418548256) (lf 188423)) (node (lf 11342766245) (lf 783713203023888414) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531386436) (lf 963872581281824826) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023635) (lf 127558584336488) (lf 2023635) (lf 2023635))) (node (node (lf 96217938911371) (lf 9060483126) (lf 999902482509824038) (lf 96217938911371)) (node (lf 3959857203) (lf 98964502642732) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557713788998) (lf 126451891093588) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3293449) (lf 7674701295563557027852) (lf 3293449) (lf 3293449))) (node (node (lf 963853893275631750) (lf 8926462048) (lf 1044956072446328892) (lf 963853893275631750)) (node (lf 1414164371814629418) (lf 918829987132964910) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 827491) (lf 1022405086275698708) (lf 827491) (lf 827491)) (node (lf 3309887) (lf 999917874062229518) (lf 3309887) (lf 3309887))) (node (node (lf 12819095695) (lf 117653515976732) (lf 12819095695) (lf 12819095695)) (node (lf 1613893) (lf 981883682867068980) (lf 1613893) (lf 1613893)) (node (lf 13355938164704931299370) (lf 1044959919260631078) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3375485) (lf 990879889018322966) (lf 3375485) (lf 3375485)))) (node (node (node (lf 598041) (lf 8926511148) (lf 7674737335355692335136) (lf 598041)) (node (lf 11745452195) (lf 86867861487646) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 981896874993238092) (lf 130305886822541) (lf 130305886822541)) (node (lf 958517) (lf 6493920523659648335884) (lf 958517) (lf 958517))) (node (node (lf 5436219409) (lf 102263641866298) (lf 7010609521500759752752) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 112155823800364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 119854821277786) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227927) (lf 6051198666989325418510) (lf 3227927) (lf 3227927))) (node (node (lf 12416393367) (lf 126452897923174) (lf 990906280519008326) (lf 12416393367)) (node (lf 4094074925) (lf 963865985822670894) (lf 4094074925) (lf 4094074925)) (node (lf 128108474179749) (lf 1022408384944848918) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244369) (lf 999887088138846228) (lf 3244369) (lf 3244369))) (node (node (lf 88521290481808) (lf 112158239719452) (lf 88521290481808) (lf 88521290481808)) (node (lf 1630279) (lf 112158642372662) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 1022431476971077688) (lf 7315693613) (lf 7315693613)) (node (lf 86870478536732) (lf 7231952421693516349462) (lf 86870478536732) (lf 86870478536732))))) (node (node (node (node (lf 286739) (lf 126452897726492) (lf 990910675344359446) (lf 286739)) (node (lf 1026919682161262724) (lf 125351037239324) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047028805) (lf 119855223881782) (lf 7047028805) (lf 7047028805)) (node (lf 1958065) (lf 124809469460540) (lf 1958065) (lf 1958065))) (node (node (lf 1006739467) (lf 98964972421172) (lf 6936804524210208047140) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 86867861733406) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396576851988690042896) (lf 8053751886) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13872496543863466164312) (lf 990879888347234316) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161207443) (lf 9060483150) (lf 7010609525898806263864) (lf 14161207443)) (node (lf 31339772796951) (lf 125351037239340) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564262040) (lf 1022408384273760268) (lf 14564262040) (lf 14564262040)) (node (lf 3227943) (lf 999887087736193038) (lf 3227943) (lf 3227943))) (node (node (lf 981886983952547978) (lf 119852807585820) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 12819226783) (lf 98962489393204) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 1022424878290599968) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490145) (lf 999900282278576148) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597603) (lf 1035914782559158279) (lf 7010555469509138186272) (lf 1597603)) (node (lf 1035923583015338118) (lf 981871586225520670) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302231115) (lf 963872580610670650) (lf 5302231115) (lf 5302231115)) (node (lf 974947) (lf 1022435876628267088) (lf 974947) (lf 974947))) (node (node (lf 918813498284261508) (lf 98964973010996) (lf 6789194543922755797030) (lf 918813498284261508)) (node (lf 8781505959233624260750) (lf 837765192095219756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569923) (lf 1026938369496236116) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640382) (lf 999895883695128588) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 98966248267908) (lf 9060728916) (lf 7231979464182001549372) (lf 98966248267908)) (node (lf 66524279119897) (lf 963865983540707374) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810636) (lf 1022407284896333838) (lf 1810636) (lf 1810636)) (node (lf 3277113) (lf 7969840194643703595022) (lf 3277113) (lf 3277113))) (node (node (lf 10551816850933027094542) (lf 98961281417244) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1515697) (lf 963869282075787316) (lf 1515697) (lf 1515697)) (node (lf 15638241481) (lf 124809335046180) (lf 15638241481) (lf 15638241481)) (node (lf 3482023) (lf 990910675210141716) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 112159112134700) (lf 8560136014899087638560) (lf 1237127)) (node (lf 11879653541) (lf 783713205037154334) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301387) (lf 981886981804605498) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056371) (lf 6051171644292049518604) (lf 2056371) (lf 2056371))) (node (node (lf 783713206245908614) (lf 126452763508790) (lf 999903582021468198) (lf 783713206245908614)) (node (lf 12148170899) (lf 119852807667756) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 8486484176279750525014) (lf 122610110882003) (lf 122610110882003)) (node (lf 3260685) (lf 990899679556829196) (lf 3260685) (lf 3260685))) (node (node (lf 1677910037) (lf 8456503303) (lf 990906279982137406) (lf 1677910037)) (node (lf 105015911276715) (lf 963865983540903982) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876195) (lf 846758100450377748) (lf 1876195) (lf 1876195)) (node (lf 3195205) (lf 6124994653782087483412) (lf 3195205) (lf 3195205))) (node (node (lf 8191210140627843072142) (lf 8053506076) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926090784102505085681668) (lf 98964503003188) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941675) (lf 1130506872374657072) (lf 1941675) (lf 1941675)) (node (lf 3473789) (lf 6789140491931134230550) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1187975) (lf 95666437537838) (lf 7969930276531855818784) (lf 1187975)) (node (lf 12550758539) (lf 86869874753566) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 1026932871938080844) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443547829) (lf 7674512144379207122956) (lf 16443547829) (lf 16443547829))) (node (node (lf 14026940559) (lf 1035930175722176517) (lf 7969840213335401267248) (lf 14026940559)) (node (lf 103915996995749) (lf 117653516173356) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061472918) (lf 1035947769519194202) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3490077) (lf 990873291411587086) (lf 3490077) (lf 3490077))) (node (node (lf 14563877013) (lf 9060728952) (lf 122060556255302) (lf 14563877013)) (node (lf 12685107381) (lf 8486484154289517969454) (lf 12685107381) (lf 12685107381)) (node (lf 9003074083391570215076) (lf 1022420479572934678) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424597) (lf 990882087907393556) (lf 3424597) (lf 3424597))) (node (node (lf 11476967587) (lf 8053702684) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 125351037091894) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941733) (lf 124809469427768) (lf 1941733) (lf 1941733)) (node (lf 98964972404764) (lf 999900282412793878) (lf 98964972404764) (lf 98964972404764))))) (node (node (node (node (lf 1138821) (lf 8926511132) (lf 7010501426313609642016) (lf 1138821)) (node (lf 56628540203047) (lf 1035953265466703900) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 8456503350) (lf 13490512069) (lf 13490512069)) (node (lf 1941713) (lf 972881979761164350) (lf 1941713) (lf 1941713))) (node (node (lf 13624254603) (lf 98964972617780) (lf 8560118002699601379364) (lf 13624254603)) (node (lf 97318524477583) (lf 963857189729648670) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432081) (lf 1035945568885194830) (lf 14027432081) (lf 14027432081)) (node (lf 13872496542763149099064) (lf 990882087370522636) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 29139004497941) (lf 9060679758) (lf 7674701319752812838968) (lf 29139004497941)) (node (lf 31339772698647) (lf 125352379449388) (lf 31339772698647) (lf 31339772698647)) (node (lf 23220412490) (lf 1022420478901846028) (lf 23220412490) (lf 23220412490)) (node (lf 3457325) (lf 6936723447322287325198) (lf 3457325) (lf 3457325))) (node (node (lf 33537050976269) (lf 8053424156) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564861) (lf 837768492375031860) (lf 1564861) (lf 1564861)) (node (lf 57731273498665) (lf 124809335013408) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457381) (lf 7969840197942238478356) (lf 3457381) (lf 3457381)))) (node (node (node (lf 303109) (lf 86870345105438) (lf 999895885037305888) (lf 303109)) (node (lf 3825541159) (lf 86869472018462) (lf 3825541159) (lf 3825541159)) (node (lf 6107521091) (lf 102263037739066) (lf 6107521091) (lf 6107521091)) (node (lf 13651122103079349665842) (lf 120960775381080) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 25840603766799) (lf 102258474139655) (lf 8560081975002093977638) (lf 25840603766799)) (node (lf 1369121227842846736) (lf 98959670804524) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 48933972254741) (lf 119853210615892) (lf 48933972254741) (lf 48933972254741)) (node (lf 3416479) (lf 999900281741705228) (lf 3416479) (lf 3416479))) (node (node (lf 84023517438318590189256710) (lf 117656804851798) (lf 8560145037491505184828) (lf 84023517438318590189256710)) (node (lf 12416622761) (lf 95665565122606) (lf 12416622761) (lf 12416622761)) (node (lf 122610177982622) (lf 846754801915494414) (lf 122610177982622) (lf 122610177982622)) (node (lf 3391803) (lf 999903580410855438) (lf 3391803) (lf 3391803))) (node (node (lf 14966595743) (lf 1026919677798285340) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 98962489638964) (lf 1597507) (lf 1597507)) (node (lf 893003) (lf 1022418281623388198) (lf 893003) (lf 893003)) (node (lf 3506547) (lf 6051252714582900473878) (lf 3506547) (lf 3506547)))) (node (node (node (lf 139271) (lf 119855827861548) (lf 7969849211738563002400) (lf 139271)) (node (lf 15637815465) (lf 810734800788160542) (lf 15637815465) (lf 15637815465)) (node (lf 121509793849485) (lf 102263037886522) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224480056518695862450) (lf 6936615359831718608908) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731791) (lf 8926511158) (lf 990910676418101286) (lf 2214731791)) (node (lf 1482805) (lf 8456159276) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 117656200675414) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178773) (lf 7969930265536739541004) (lf 3178773) (lf 3178773))) (node (node (lf 2214797333) (lf 125352782102533) (lf 122060556189758) (lf 2214797333)) (node (lf 9224227824150620029098) (lf 95665565319214) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 1022431474555158548) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 990874391325884436) (lf 3342661) (lf 3342661))) (node (node (lf 53328528793617) (lf 102260219002908) (lf 53328528793617) (lf 53328528793617)) (node (lf 112713432342723) (lf 102259816349750) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859787) (lf 124809335144496) (lf 1859787) (lf 1859787)) (node (lf 3383707) (lf 7305658333195195957270) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187973) (lf 837765192095219719) (lf 990910676015448096) (lf 1187973)) (node (lf 26941055082509) (lf 837756398552432670) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523139655) (lf 8043744298613848326220) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147495) (lf 5903633720499123699724) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 102263037575175) (lf 990896383437815856) (lf 11879587985)) (node (lf 101716973625493) (lf 119852807913516) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882133) (lf 126451891093600) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178785) (lf 6493929531958414721038) (lf 3178785) (lf 3178785))) (node (node (lf 12550660243) (lf 86867055984668) (lf 1044956073788506192) (lf 12550660243)) (node (lf 34638576148511) (lf 1035923578652721198) (lf 34638576148511) (lf 34638576148511)) (node (lf 108203214782563847118798886) (lf 124809334931478) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277145) (lf 990883187419037716) (lf 3277145) (lf 3277145))) (node (node (lf 12013887651) (lf 125351037141020) (lf 12013887651) (lf 12013887651)) (node (lf 127008023060679) (lf 119852807913526) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523735143) (lf 882808887701962812) (lf 8523735143) (lf 8523735143)) (node (lf 9060139036) (lf 990895282181341206) (lf 9060139036) (lf 9060139036)))))) (node (node (node (node (node (lf 90119) (lf 9060335644) (lf 990899680227917846) (lf 90119)) (node (lf 88253503491431971867082756) (lf 117654187327516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 117654187327542) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 1022431477239513148) (lf 7449731119) (lf 7449731119))) (node (node (lf 1384593) (lf 95666437881902) (lf 1044957170078908448) (lf 1384593)) (node (lf 1433647) (lf 918821193455861790) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758518798) (lf 1026932871938179148) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8523800631) (lf 6051252709085342334988) (lf 8523800631) (lf 8523800631))) (node (node (lf 1543675923) (lf 1026932871938015239) (lf 990906279042613296) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 117654187327532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103972048106303450790821912) (lf 126452293894246) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3178789) (lf 6125039686479826386958) (lf 3178789) (lf 3178789))) (node (node (lf 14698373267) (lf 98959536521244) (lf 14698373267) (lf 14698373267)) (node (lf 34638307647519) (lf 1026916381008625710) (lf 34638307647519) (lf 34638307647519)) (node (lf 135805324288167) (lf 1022407286104293408) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440987) (lf 990888684977258516) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204359) (lf 810734803405406238) (lf 7010510433512864399392) (lf 1204359)) (node (lf 96218610196643) (lf 8456699932) (lf 96218610196643) (lf 96218610196643)) (node (lf 14564270277) (lf 126452293746742) (lf 14564270277) (lf 14564270277)) (node (lf 15638077617) (lf 124809335308356) (lf 15638077617) (lf 15638077617))) (node (node (lf 1663115) (lf 963869285229969460) (lf 8560145024297365651492) (lf 1663115)) (node (lf 105015105872015) (lf 86869875097630) (lf 105015105872015) (lf 105015105872015)) (node (lf 5704933443) (lf 8053850190) (lf 5704933443) (lf 5704933443)) (node (lf 25502318652) (lf 999890386136907788) (lf 25502318652) (lf 25502318652))) (node (node (lf 83418980840614172431630340) (lf 6443139079) (lf 990906279579484216) (lf 83418980840614172431630340)) (node (lf 93696104730988573316399126) (lf 6862999539014284247086) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14967070931) (lf 1022435872064864268) (lf 14967070931) (lf 14967070931)) (node (lf 3244337) (lf 7674638246268285353998) (lf 3244337) (lf 3244337))) (node (node (lf 1302559) (lf 95663954444316) (lf 1302559) (lf 1302559)) (node (lf 1564833) (lf 837768494790950964) (lf 1564833) (lf 1564833)) (node (lf 13282128667113555558440) (lf 1022413883442593828) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178857) (lf 7674701299961603538964) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1613957) (lf 98964972404780) (lf 999900283083882528) (lf 1613957)) (node (lf 3825606697) (lf 783713201815928862) (lf 3825606697) (lf 3825606697)) (node (lf 14698504331) (lf 1035930175722389562) (lf 14698504331) (lf 14698504331)) (node (lf 2007219) (lf 14899970147) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723237347941498886) (lf 8926167094) (lf 7010609516003201613862) (lf 81605370723237347941498886)) (node (lf 1450129) (lf 1026919677798285356) (lf 1450129) (lf 1450129)) (node (lf 12544308436063486509076) (lf 8456503380) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3211529) (lf 999902480764993548) (lf 3211529) (lf 3211529))) (node (node (lf 118208171532435) (lf 119855693889626) (lf 990910677894496316) (lf 118208171532435)) (node (lf 1414164371881812018) (lf 8412553062806469427246) (lf 1414164371881812018) (lf 1414164371881812018)) (node (lf 193520556769312) (lf 124809334865934) (lf 193520556769312) (lf 193520556769312)) (node (lf 3244349) (lf 990906276760911886) (lf 3244349) (lf 3244349))) (node (node (lf 10671546511) (lf 112155286749212) (lf 10671546511) (lf 10671546511)) (node (lf 14161584323) (lf 963869284357554228) (lf 14161584323) (lf 14161584323)) (node (lf 811083) (lf 1022431475763118118) (lf 811083) (lf 811083)) (node (lf 3449251) (lf 7010483406417541988374) (lf 3449251) (lf 3449251)))) (node (node (node (lf 335889) (lf 126450682658823) (lf 7969876233336327274528) (lf 335889)) (node (lf 3959791659) (lf 86867056181278) (lf 3959791659) (lf 3959791659)) (node (lf 130306155323533) (lf 1035930177333149754) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121131061) (lf 999877191997177868) (lf 8121131061) (lf 8121131061))) (node (node (lf 5435957261) (lf 102263507550266) (lf 990893084902883376) (lf 5435957261)) (node (lf 31339638464533) (lf 1026922976333217836) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 117656200872022) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326229) (lf 122060555780108) (lf 3326229) (lf 3326229))) (node (node (lf 5973155865) (lf 126452293746693) (lf 990906280384790596) (lf 5973155865)) (node (lf 4094124077) (lf 95665565368366) (lf 4094124077) (lf 4094124077)) (node (lf 130307766132933) (lf 1044959918052671508) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440973) (lf 7674566191972782178324) (lf 3440973) (lf 3440973))) (node (node (lf 10625756950164750401552) (lf 112155823800348) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1026930679425286276) (lf 102263037575222) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941613) (lf 1022421581366280248) (lf 1941613) (lf 1941613)) (node (lf 3539327) (lf 7010555464011580047382) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 155659) (lf 9060483100) (lf 999907978994302998) (lf 155659)) (node (lf 810740302977712260) (lf 1026940568519524380) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047028807) (lf 1026940568519524406) (lf 7047028807) (lf 7047028807)) (node (lf 1958121) (lf 124809335242812) (lf 1958121) (lf 1958121))) (node (node (lf 1646761) (lf 95666438127662) (lf 990888686051000356) (lf 1646761)) (node (lf 34637770711055) (lf 86869874950174) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412305) (lf 112158642733132) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577781975) (lf 7305631306099873546252) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 117653516173319) (lf 122060556075056) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 119853210615852) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564376728) (lf 1022399588180606988) (lf 14564376728) (lf 14564376728)) (node (lf 3309861) (lf 7674566188674247294990) (lf 3309861) (lf 3309861))) (node (node (lf 119859250970770) (lf 5234851868) (lf 119859250970770) (lf 119859250970770)) (node (lf 11732412989545260630046) (lf 98961281433652) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9076870068535266394310) (lf 846764697520144416) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408225) (lf 7231952420594004721684) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597579) (lf 86870478929950) (lf 8560036935707285307424) (lf 1597579)) (node (lf 8486285992611741450374) (lf 837756396002181150) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 918836586618650682) (lf 15638143177) (lf 15638143177)) (node (lf 958563) (lf 124809335324742) (lf 958563) (lf 958563))) (node (node (lf 81000833945388945089052676) (lf 1035926879402246196) (lf 999917875538624548) (lf 81000833945388945089052676)) (node (lf 8781442908838841073806) (lf 86869875294238) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698602707) (lf 126452293746766) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563640382) (lf 7674638245168773726220) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 83572884127876) (lf 8053751815) (lf 122060556140600) (lf 83572884127876)) (node (lf 66524279136297) (lf 918829986595913774) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832845004) (lf 1044959917515800588) (lf 14832845004) (lf 14832845004)) (node (lf 3424565) (lf 990893082621181966) (lf 3424565) (lf 3424565))) (node (node (lf 34636696838159) (lf 98959670804508) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548465) (lf 918833286473154612) (lf 1548465) (lf 1548465)) (node (lf 128108608659625) (lf 1022421580024102948) (lf 128108608659625) (lf 128108608659625)) (node (lf 3342697) (lf 990899680093700116) (lf 3342697) (lf 3342697)))) (node (node (node (lf 319495) (lf 9060139052) (lf 7969840204539308245024) (lf 319495)) (node (lf 11879653543) (lf 8412499010814847860766) (lf 11879653543) (lf 11879653543)) (node (lf 12249124497688531386380) (lf 963872582892437562) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023603) (lf 127558584352872) (lf 2023603) (lf 2023603))) (node (node (lf 6420178585566483398790) (lf 125351036895237) (lf 8560136018197622521894) (lf 6420178585566483398790)) (node (lf 3959873587) (lf 102258474139692) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419557713788950) (lf 126452293746772) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3326217) (lf 990896381021896716) (lf 3326217) (lf 3326217))) (node (node (lf 963857191877664902) (lf 9060679776) (lf 990899682912272446) (lf 963857191877664902)) (node (lf 12819341499) (lf 918829987938271278) (lf 12819341499) (lf 12819341499)) (node (lf 843875) (lf 1022407285298987028) (lf 843875) (lf 843875)) (node (lf 3350935) (lf 122060555796494) (lf 3350935) (lf 3350935))) (node (node (lf 14966579343) (lf 119852807667740) (lf 14966579343) (lf 14966579343)) (node (lf 46734412161093) (lf 981883683269722164) (lf 46734412161093) (lf 46734412161093)) (node (lf 1958125) (lf 1022418282294476848) (lf 1958125) (lf 1958125)) (node (lf 3391869) (lf 999887088273063958) (lf 3391869) (lf 3391869)))) (node (node (node (lf 598057) (lf 8456077319) (lf 7969885240535582031904) (lf 598057)) (node (lf 12550791339) (lf 1026907583170396190) (lf 12550791339) (lf 12550791339)) (node (lf 130306960629901) (lf 112158642389068) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852564565) (lf 6789068428839538032652) (lf 7852564565) (lf 7852564565))) (node (node (lf 9731956877) (lf 1026922976333217797) (lf 7231970450385677025328) (lf 9731956877)) (node (lf 103916265447603) (lf 112156629106732) (lf 103916265447603) (lf 103916265447603)) (node (lf 8191327264458147414166) (lf 119855223930970) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3277079) (lf 6493920524759159963662) (lf 3277079) (lf 3277079))) (node (node (lf 14563877015) (lf 8456699909) (lf 990910678565584966) (lf 14563877015)) (node (lf 4094074909) (lf 963865986225324078) (lf 4094074909) (lf 4094074909)) (node (lf 9003074085041039229124) (lf 1022413882503069718) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260753) (lf 8560009907512451268628) (lf 3260753) (lf 3260753))) (node (node (lf 2617548835) (lf 112158642372636) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 5637783606) (lf 47834058006599) (lf 47834058006599)) (node (lf 893005) (lf 1022435875017654328) (lf 893005) (lf 893005)) (node (lf 8925839388) (lf 7674674279463350894614) (lf 8925839388) (lf 8925839388))))) (node (node (node (node (lf 548883) (lf 8926461980) (lf 999917874599100438) (lf 548883)) (node (lf 1026919682362613892) (lf 126450683084828) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5973352521) (lf 125351037239350) (lf 5973352521) (lf 5973352521)) (node (lf 1941737) (lf 1044938474623098940) (lf 1941737) (lf 1941737))) (node (node (lf 9597722763) (lf 837768495663366196) (lf 7010591500505180471332) (lf 9597722763)) (node (lf 97318524510375) (lf 86869472346142) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396644407632502259728) (lf 8456405070) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13872496543863466164280) (lf 999887087601975308) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1466515) (lf 125351037091847) (lf 7969840217733447778360) (lf 1466515)) (node (lf 34638441930791) (lf 126450683084844) (lf 34638441930791) (lf 34638441930791)) (node (lf 1794139) (lf 1022413881831981068) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 6493992582353198022670) (lf 3260711) (lf 3260711))) (node (node (lf 18143888187405) (lf 6442811420) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911243935) (lf 98964100005940) (lf 105015911243935) (lf 105015911243935)) (node (lf 1908841) (lf 1022425977802244128) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 7010609506107596963860) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 1035914784774340638) (lf 7674638256163890004000) (lf 7158066364012550996100)) (node (lf 1384489) (lf 86867861405726) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 102261024473146) (lf 6107537483) (lf 6107537483)) (node (lf 974931) (lf 124809335406672) (lf 974931) (lf 974931))) (node (node (lf 112159649513604) (lf 98964502642695) (lf 6936768496512700645414) (lf 112159649513604)) (node (lf 1450033) (lf 95663954444332) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1035945568885194836) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 6936804511016068513804) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 1026938371845161046) (lf 7969849227131725791292) (lf 1237015)) (node (lf 11511025036863824265240) (lf 95663954509870) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610245099679) (lf 1022408384407977998) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309881) (lf 990895281644470286) (lf 3309881) (lf 3309881))) (node (node (lf 10805829783) (lf 98961684070428) (lf 10805829783) (lf 10805829783)) (node (lf 1515681) (lf 98964100202548) (lf 1515681) (lf 1515681)) (node (lf 1049465172316979368) (lf 124809469263908) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3359091) (lf 999917874464882708) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1368199) (lf 112155286667271) (lf 7231979448788838760480) (lf 1368199)) (node (lf 12416524453) (lf 810734797969588254) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082829) (lf 1026922976333529146) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 6124958620587021942796) (lf 1859795) (lf 1859795))) (node (node (lf 783713206178758790) (lf 8926462006) (lf 999906880556400678) (lf 783713206178758790)) (node (lf 12550824099) (lf 6442893356) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 981902374564741206) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293453) (lf 7674737324360576057356) (lf 3293453) (lf 3293453))) (node (node (lf 2214797335) (lf 9060728928) (lf 999913479236878398) (lf 2214797335)) (node (lf 12819325107) (lf 981880382318821422) (lf 12819325107) (lf 12819325107)) (node (lf 1892579) (lf 1022420479438716948) (lf 1892579) (lf 1892579)) (node (lf 3227973) (lf 6789077440436839301140) (lf 3227973) (lf 3227973))) (node (node (lf 1318945) (lf 8456159260) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 1026919679543509044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958115) (lf 1022421580829409328) (lf 1958115) (lf 1958115)) (node (lf 3506557) (lf 6936714444521079078934) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1253511) (lf 95661135872007) (lf 990906277968871456) (lf 1253511)) (node (lf 837765199679471754) (lf 837756397344473118) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8707854109071898132620) (lf 1035940071327039564) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443539636) (lf 990873291277369356) (lf 16443539636) (lf 16443539636))) (node (node (lf 10805715085) (lf 1035930175722176519) (lf 990895283926171696) (lf 10805715085)) (node (lf 103915996995733) (lf 6443089964) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798001593970114710) (lf 119855224127578) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522845) (lf 999880490666328078) (lf 3522845) (lf 3522845))) (node (node (lf 12416458905) (lf 86864371630108) (lf 990910679236673616) (lf 12416458905)) (node (lf 12685099188) (lf 981880384332185646) (lf 12685099188) (lf 12685099188)) (node (lf 1892455) (lf 1022421579084578838) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 6494001592850987663380) (lf 3424599) (lf 3424599))) (node (node (lf 12013838499) (lf 8456355868) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 126450682937398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941709) (lf 1044959920468590648) (lf 1941709) (lf 1941709)) (node (lf 98959536390151) (lf 8560117995003019984918) (lf 98959536390151) (lf 98959536390151))))) (node (node (node (node (lf 1204357) (lf 9060728860) (lf 990882088712699936) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 125352379449372) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399367) (lf 1035953265466703926) (lf 14027399367) (lf 14027399367)) (node (lf 1941681) (lf 138003474792510) (lf 1941681) (lf 1941681))) (node (node (lf 1171595) (lf 98961281417223) (lf 7010609514903689986084) (lf 1171595)) (node (lf 105015240155279) (lf 963857190132301854) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912656949392) (lf 117655797940302) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056411) (lf 6494001588452941152268) (lf 2056411) (lf 2056411))) (node (node (lf 46731190542357) (lf 8456355847) (lf 990896383974686776) (lf 46731190542357)) (node (lf 34638307680295) (lf 125352782102572) (lf 34638307680295) (lf 34638307680295)) (node (lf 190221619183690) (lf 1022421578413490188) (lf 190221619183690) (lf 190221619183690)) (node (lf 3359023) (lf 990883187016384526) (lf 3359023) (lf 3359023))) (node (node (lf 1279055281669775380) (lf 8456077340) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 12819308721) (lf 7896044232040197341236) (lf 12819308721) (lf 12819308721)) (node (lf 66527500755017) (lf 138003474546720) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359079) (lf 990895282047123476) (lf 3359079) (lf 3359079)))) (node (node (node (lf 565253) (lf 86869874556935) (lf 6936804522011184791584) (lf 565253)) (node (lf 7046766631) (lf 86869874671646) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 963872580610719802) (lf 13758980291) (lf 13758980291)) (node (lf 2023669) (lf 124809335472216) (lf 2023669) (lf 2023669))) (node (node (lf 43432789811215) (lf 112159112134710) (lf 6936804525309719674918) (lf 43432789811215)) (node (lf 1369121227708629008) (lf 837768490630152236) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12544308436063486623812) (lf 119854821228628) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3449251) (lf 7010609501709550452748) (lf 3449251) (lf 3449251))) (node (node (lf 84023517546404981246148614) (lf 117656804900950) (lf 990899682778054716) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 95665967775790) (lf 12416622745) (lf 12416622745)) (node (lf 14967062686) (lf 1022420479036063758) (lf 14967062686) (lf 14967062686)) (node (lf 3440955) (lf 8560145012202737745934) (lf 3440955) (lf 3440955))) (node (node (lf 88521357582479) (lf 1035926877187244060) (lf 88521357582479) (lf 88521357582479)) (node (lf 4765294659) (lf 98964100251700) (lf 4765294659) (lf 4765294659)) (node (lf 892971) (lf 846767996055027750) (lf 892971) (lf 892971)) (node (lf 3252619) (lf 6125039690877872898070) (lf 3252619) (lf 3252619)))) (node (node (node (lf 204807) (lf 9060483116) (lf 990896382364074016) (lf 204807)) (node (lf 15637881001) (lf 810734802398773278) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301381) (lf 8486529196882861523002) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007157) (lf 7010402336126691033100) (lf 2007157) (lf 2007157))) (node (node (lf 3288473615) (lf 8456159239) (lf 999917875672842278) (lf 3288473615)) (node (lf 31339638579221) (lf 918836583665713196) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415303) (lf 1026938370838528086) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195157) (lf 990906276626694156) (lf 3195157) (lf 3195157))) (node (node (lf 3825410069) (lf 125353252077668) (lf 1044956072580546622) (lf 3825410069)) (node (lf 1548349) (lf 95665967972398) (lf 1548349) (lf 1548349)) (node (lf 57731139018789) (lf 1022435872601735188) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162439) (lf 999881590580625428) (lf 3162439) (lf 3162439))) (node (node (lf 53328528777241) (lf 963872580610506780) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311491) (lf 102260219002934) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859755) (lf 138003474677808) (lf 1859755) (lf 1859755)) (node (lf 3408255) (lf 7674593214670058078230) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1253509) (lf 837765197262700590) (lf 999917875270189088) (lf 1253509)) (node (lf 33538393350157) (lf 8412553054010376405022) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523106831) (lf 963882476886474828) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121147479) (lf 6789077436038792790028) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027071633) (lf 102263642112058) (lf 999903582692556848) (lf 14027071633)) (node (lf 134702591025317) (lf 6443139116) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769431) (lf 126452293746784) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211553) (lf 6936651389728249266190) (lf 3211553) (lf 3211553))) (node (node (lf 14698143891) (lf 86867861291036) (lf 122060556402776) (lf 14698143891)) (node (lf 69823216705591) (lf 95665565466670) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214755541699262988326) (lf 138003474464790) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293529) (lf 6789194534027151147028) (lf 3293529) (lf 3293529))) (node (node (lf 8338730055520019054755) (lf 126450682986524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 6443139126) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449927759) (lf 1022424880169648188) (lf 7449927759) (lf 7449927759)) (node (lf 102263507337244) (lf 999902481436082198) (lf 102263507337244) (lf 102263507337244)))))) (node (node (node (node (node (lf 155655) (lf 9060384796) (lf 999906879482658838) (lf 155655)) (node (lf 88255274414891845003001860) (lf 117655797940252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 117655797940278) (lf 4899528773) (lf 4899528773)) (node (lf 1958119) (lf 972880880249536572) (lf 1958119) (lf 1958119))) (node (node (lf 1646737) (lf 1026916381478387758) (lf 8560036937906308562980) (lf 1646737)) (node (lf 34637904994343) (lf 918821193858514974) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 112158239883340) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 6493974566855176880140) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 1035940073541779532) (lf 999913478297354288) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 1026938369496236076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103972048137830297584074776) (lf 138001326563388) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3195173) (lf 6493974567954688507918) (lf 3195173) (lf 3195173))) (node (node (lf 14698373259) (lf 3624239132) (lf 14698373259) (lf 14698373259)) (node (lf 69823216672815) (lf 1035923580263383086) (lf 69823216672815) (lf 69823216672815)) (node (lf 128108608413863) (lf 1022408385615937568) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490139) (lf 999895884231999508) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597575) (lf 86865042718725) (lf 7674593220167616217120) (lf 1597575)) (node (lf 127005338443943) (lf 783713199668428830) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 8456699958) (lf 15638012101) (lf 15638012101)) (node (lf 1712305) (lf 124809469526084) (lf 1712305) (lf 1712305))) (node (node (lf 24740957921293) (lf 981883683739484212) (lf 990899681167441956) (lf 24740957921293)) (node (lf 131403384938639) (lf 8486529181489698734110) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933395) (lf 8456503374) (lf 5704933395) (lf 5704933395)) (node (lf 25502253116) (lf 6789194529629104635916) (lf 25502253116) (lf 25502253116))) (node (node (lf 83418980840616371656237060) (lf 9060483156) (lf 999913478834225208) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 810743596881182766) (lf 1515577) (lf 1515577)) (node (lf 14967070923) (lf 124809334849548) (lf 14967070923) (lf 14967070923)) (node (lf 3260721) (lf 7969786151448175050766) (lf 3260721) (lf 3260721))) (node (node (lf 18144022421519) (lf 1026916379263352860) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685090993) (lf 837768495193604148) (lf 12685090993) (lf 12685090993)) (node (lf 108807751456828358694338600) (lf 1022418281489170468) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211625) (lf 990896381558767636) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1105927) (lf 98965106622508) (lf 8560118000500578123808) (lf 1105927)) (node (lf 7046832169) (lf 783713202218582046) (lf 7046832169) (lf 7046832169)) (node (lf 1679437) (lf 102262635135034) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 15235530972) (lf 2056439) (lf 2056439))) (node (node (lf 81605370723245044590043142) (lf 119855693643830) (lf 7969840207837843128358) (lf 81605370723245044590043142)) (node (lf 1466419) (lf 1035926877187244076) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 125352379449428) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 8560136003903971360780) (lf 3227913) (lf 3227913))) (node (node (lf 711652314142883974) (lf 119855223881733) (lf 999917877149237308) (lf 711652314142883974)) (node (lf 1414164371881812010) (lf 837765196256067630) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 193520556703776) (lf 138003474399246) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162431) (lf 999913476015652878) (lf 3162431) (lf 3162431))) (node (node (lf 12819095703) (lf 5234933788) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 963869284760207412) (lf 13624729795) (lf 13624729795)) (node (lf 811051) (lf 124809335062566) (lf 811051) (lf 811051)) (node (lf 3187075) (lf 7231844335302459260950) (lf 3187075) (lf 3187075)))) (node (node (node (lf 598033) (lf 8926461996) (lf 990899680899006496) (lf 598033)) (node (lf 3959808043) (lf 963857187447685150) (lf 3959808043) (lf 3959808043)) (node (lf 130306960629957) (lf 102263038083130) (lf 130306960629957) (lf 130306960629957)) (node (lf 958565) (lf 5903624713299868942348) (lf 958565) (lf 958565))) (node (node (lf 3288604689) (lf 981886982274367546) (lf 999900284157624368) (lf 3288604689)) (node (lf 33538661720085) (lf 102262634922028) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 1026940568519573594) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162391) (lf 1044956069225103372) (lf 3162391) (lf 3162391))) (node (node (lf 10268893333) (lf 126452763705446) (lf 990910678431367236) (lf 10268893333)) (node (lf 4094124061) (lf 95665968021550) (lf 4094124061) (lf 4094124061)) (node (lf 134705812644037) (lf 1022405086409916438) (lf 134705812644037) (lf 134705812644037)) (node (lf 3457357) (lf 7969714097152671875092) (lf 3457357) (lf 3457357))) (node (node (lf 10805829785) (lf 1026932871938015260) (lf 10805829785) (lf 10805829785)) (node (lf 1026932878448541828) (lf 112155823800374) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 893029) (lf 882806688678707256) (lf 893029) (lf 893029)) (node (lf 8926117895) (lf 999895884366217238) (lf 8926117895) (lf 8926117895))))) (node (node (node (node (lf 286731) (lf 125353386082332) (lf 990906277297782806) (lf 286731)) (node (lf 1026913085091496068) (lf 119854821228572) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436416069) (lf 1035947767908483126) (lf 5436416069) (lf 5436416069)) (node (lf 16040927441) (lf 138003474776124) (lf 16040927441) (lf 16040927441))) (node (node (lf 7379454317793767374980) (lf 95665967710215) (lf 999895885305741348) (lf 7379454317793767374980)) (node (lf 91277957943850287122169894) (lf 963857187447930910) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750395977) (lf 117653516222542) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577773782) (lf 7674566187574735667212) (lf 16577773782) (lf 16577773782))) (node (node (lf 1237139) (lf 117656804573262) (lf 1044956071641022512) (lf 1237139)) (node (lf 9002857885867424645268) (lf 1026940568519524396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311374549144) (lf 1022405085738827788) (lf 119311374549144) (lf 119311374549144)) (node (lf 3162407) (lf 7969714093854136991758) (lf 3162407) (lf 3162407))) (node (node (lf 119859250970762) (lf 5637505052) (lf 119859250970762) (lf 119859250970762)) (node (lf 12819325103) (lf 98961684086836) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394278) (lf 1022420480244023328) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440993) (lf 7969822183543728963604) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335443) (lf 86870478979102) (lf 6789194540624220913696) (lf 1335443)) (node (lf 1035920284480454790) (lf 86866653446174) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560262142083443769540) (lf 918836587021303866) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 958547) (lf 124809469542470) (lf 958547) (lf 958547))) (node (node (lf 81000834017453136398098436) (lf 98964972961844) (lf 122060555976740) (lf 81000834017453136398098436)) (node (lf 8781505959783715651726) (lf 810743593928343596) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134467) (lf 8456699982) (lf 14430134467) (lf 14430134467)) (node (lf 210015244697662) (lf 7969786150348663422988) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 810731505810817156) (lf 9060679764) (lf 1044956072177893432) (lf 810731505810817156)) (node (lf 66524279136281) (lf 95662746550318) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810650) (lf 1022398488803180558) (lf 1810650) (lf 1810650)) (node (lf 3424567) (lf 999900281875922958) (lf 3424567) (lf 3424567))) (node (node (lf 1288047087694561294) (lf 837768490630152220) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 1548449) (lf 918833288083767348) (lf 1548449) (lf 1548449)) (node (lf 15638257865) (lf 1022424878559035428) (lf 15638257865) (lf 15638257865)) (node (lf 3457387) (lf 990906277163565076) (lf 3457387) (lf 3457387)))) (node (node (node (lf 581639) (lf 102263507337260) (lf 990895282852429856) (lf 581639)) (node (lf 12416524455) (lf 8486285987109820284958) (lf 12416524455) (lf 12416524455)) (node (lf 12249124496039062568972) (lf 963872583295090746) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056419) (lf 5460875833932270125068) (lf 2056419) (lf 2056419))) (node (node (lf 711647915559436422) (lf 125353251864630) (lf 7674701309857208188966) (lf 711647915559436422)) (node (lf 12550840499) (lf 5234933804) (lf 12550840499) (lf 12550840499)) (node (lf 103367511405016791359471638) (lf 8456699988) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195149) (lf 999903580276637708) (lf 3195149) (lf 3195149))) (node (node (lf 963857191810515078) (lf 8456503301) (lf 990900782423916606) (lf 963857191810515078)) (node (lf 12685107379) (lf 918829989951537198) (lf 12685107379) (lf 12685107379)) (node (lf 811075) (lf 1022408384810631188) (lf 811075) (lf 811075)) (node (lf 3547567) (lf 1044957168870948878) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 6442893340) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 1026919677798645812) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941731) (lf 846773493613166640) (lf 1941731) (lf 1941731)) (node (lf 3416479) (lf 8560009908611962896406) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605869320014184452) (lf 9060728876) (lf 990900780410650656) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 1035914782559354910) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 963882476215369804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852564533) (lf 7010429357724455305228) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805715087) (lf 1026922978548154426) (lf 7305757426680649449520) (lf 10805715087)) (node (lf 101716973740197) (lf 112158239719468) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 8486529214475047567450) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293463) (lf 6789068429939049660430) (lf 3293463) (lf 3293463))) (node (node (lf 10805780629) (lf 8926511224) (lf 999917877820325958) (lf 10805780629)) (node (lf 4094009373) (lf 981880382721572910) (lf 4094009373) (lf 4094009373)) (node (lf 9003074085041039229092) (lf 1022418280549646358) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342673) (lf 6493992585651732906004) (lf 3342673) (lf 3342673))) (node (node (lf 87650737709102135901454371) (lf 6443089948) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 56630151028807) (lf 117653516173366) (lf 56630151028807) (lf 56630151028807)) (node (lf 892973) (lf 124809335210040) (lf 892973) (lf 892973)) (node (lf 2953019399) (lf 7969822184643240591382) (lf 2953019399) (lf 2953019399))))) (node (node (node (node (lf 548899) (lf 8053293063) (lf 122060555862038) (lf 548899)) (node (lf 1368103) (lf 8053850140) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 126450683084854) (lf 7047094345) (lf 7047094345)) (node (lf 15906709713) (lf 1044959920737026108) (lf 15906709713) (lf 15906709713))) (node (node (lf 1155211) (lf 918833288956182580) (lf 990893084097576996) (lf 1155211)) (node (lf 97318524510351) (lf 86869874999326) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396644407632368042000) (lf 117654187327566) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13872496543863466033208) (lf 8560009903114404757516) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1728659) (lf 125353386082382) (lf 990895284463042616) (lf 1728659)) (node (lf 34638441930775) (lf 8053850156) (lf 34638441930775) (lf 34638441930775)) (node (lf 190221619183690) (lf 1022418279878557708) (lf 190221619183690) (lf 190221619183690)) (node (lf 3309863) (lf 6936714440123032567822) (lf 3309863) (lf 3309863))) (node (node (lf 33537319477269) (lf 125351036813340) (lf 33537319477269) (lf 33537319477269)) (node (lf 105015844126878) (lf 98964502659124) (lf 105015844126878) (lf 105015844126878)) (node (lf 66527500755045) (lf 1022431475360464928) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539297) (lf 7231970434992514236436) (lf 3539297) (lf 3539297)))) (node (node (node (lf 106501) (lf 86869471903751) (lf 7969786161343779700768) (lf 106501)) (node (lf 2751782949) (lf 1026907583170314270) (lf 2751782949) (lf 2751782949)) (node (lf 6107553867) (lf 1035930175722340410) (lf 6107553867) (lf 6107553867)) (node (lf 974899) (lf 124809469624400) (lf 974899) (lf 974899))) (node (node (lf 112159850864772) (lf 98965107228724) (lf 990888686185218086) (lf 112159850864772)) (node (lf 11215841098488869093392) (lf 1026916379263352876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972369477) (lf 117655797940308) (lf 48933972369477) (lf 48933972369477)) (node (lf 3195139) (lf 7969822179145682452492) (lf 3195139) (lf 3195139))) (node (node (lf 47832447049751) (lf 1035945571099918422) (lf 990896384243122236) (lf 47832447049751)) (node (lf 11511308765289750265880) (lf 1026916379263418414) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14967062742) (lf 1022413881966198798) (lf 14967062742) (lf 14967062742)) (node (lf 3326265) (lf 999902480899211278) (lf 3326265) (lf 3326265))) (node (node (lf 10805829775) (lf 981883680853491740) (lf 10805829775) (lf 10805829775)) (node (lf 1450145) (lf 98964502855732) (lf 1450145) (lf 1450145)) (node (lf 909421) (lf 1044959919126413348) (lf 909421) (lf 909421)) (node (lf 3391859) (lf 122060555845652) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1630343) (lf 8926167084) (lf 7305766425083811184672) (lf 1630343)) (node (lf 15637749925) (lf 6862999530218191224862) (lf 15637749925) (lf 15637749925)) (node (lf 121509793849541) (lf 1035930175722487866) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859763) (lf 6493893502061884063756) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 8053506055) (lf 990906278371524646) (lf 1187857)) (node (lf 12550824083) (lf 125351036895276) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 981902374967394390) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162383) (lf 7969885229540465754124) (lf 3162383) (lf 3162383))) (node (node (lf 3825410071) (lf 125353252028516) (lf 990910678028714046) (lf 3825410071)) (node (lf 12819325099) (lf 95663954706478) (lf 12819325099) (lf 12819325099)) (node (lf 1859779) (lf 1022421578950361108) (lf 1859779) (lf 1859779)) (node (lf 3260741) (lf 7010438369321756573716) (lf 3260741) (lf 3260741))) (node (node (lf 53328528793629) (lf 918836583665713180) (lf 53328528793629) (lf 53328528793629)) (node (lf 97926681115941660810297348) (lf 1035926878798266420) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958091) (lf 1022431476434206768) (lf 1958091) (lf 1958091)) (node (lf 3539325) (lf 999889287296352278) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1384583) (lf 95666571755566) (lf 999913477223612448) (lf 1384583)) (node (lf 24741897609229) (lf 837756397747126302) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 112158239785036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 999880490532110348) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 102262634921989) (lf 999902483180912688) (lf 11879456909)) (node (lf 99517816152213) (lf 8456355884) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 1035953265466703968) (lf 1777753) (lf 1777753)) (node (lf 3359007) (lf 5903633721598635327502) (lf 3359007) (lf 3359007))) (node (node (lf 14563942553) (lf 86865042718748) (lf 999917878491414608) (lf 14563942553)) (node (lf 1564735) (lf 981880384734838830) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 1022425977131155478) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211609) (lf 6789149498030877360148) (lf 3211609) (lf 3211609))) (node (node (lf 11476983971) (lf 119852807913500) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 8053702710) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676941) (lf 855787289937690684) (lf 15906676941) (lf 15906676941)) (node (lf 98965106622492) (lf 7010609507207108591638) (lf 98965106622492) (lf 98965106622492))))) (node (node (node (node (lf 1335429) (lf 86864371630085) (lf 999889287967440928) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 125352782102556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 125352379449398) (lf 14564270279) (lf 14564270279)) (node (lf 15906513073) (lf 124809469476926) (lf 15906513073) (lf 15906513073))) (node (node (lf 11476787339) (lf 98965106835508) (lf 990895283120865316) (lf 11476787339)) (node (lf 105015105904807) (lf 981871588239163422) (lf 105015105904807) (lf 105015105904807)) (node (lf 1728595) (lf 117656200593486) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 7010510422517748121612) (lf 2056379) (lf 2056379))) (node (node (lf 46732801187861) (lf 9060728910) (lf 999903583229427768) (lf 46732801187861)) (node (lf 30239992635415) (lf 126452293746732) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967087323) (lf 1022424876948422668) (lf 14967087323) (lf 14967087323)) (node (lf 3457327) (lf 999890386271125518) (lf 3457327) (lf 3457327))) (node (node (lf 1279055281669775372) (lf 95661135872028) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 12819308705) (lf 8043618184630142189620) (lf 12819308705) (lf 12819308705)) (node (lf 66527500754985) (lf 124809469231136) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408231) (lf 999902481301864468) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1155205) (lf 86870479323166) (lf 7010591498306157215776) (lf 1155205)) (node (lf 3288670245) (lf 6641611579735509680158) (lf 3288670245) (lf 3288670245)) (node (lf 14698520779) (lf 981886979388637242) (lf 14698520779) (lf 14698520779)) (node (lf 2056437) (lf 122060287008856) (lf 2056437) (lf 2056437))) (node (node (lf 43433863667727) (lf 8926117942) (lf 7674674288259443916838) (lf 43433863667727)) (node (lf 11879702673) (lf 918833285130780716) (lf 11879702673) (lf 11879702673)) (node (lf 12544182333624451366932) (lf 119855223881812) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3514795) (lf 7674692288364302270476) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546408279848181766) (lf 1026940568519524357) (lf 8560172059089269456956) (lf 84023517546408279848181766)) (node (lf 101716906541208) (lf 837765193437495342) (lf 101716906541208) (lf 101716906541208)) (node (lf 14967029918) (lf 1022431474152505358) (lf 14967029918) (lf 14967029918)) (node (lf 3506491) (lf 999906878945787918) (lf 3506491) (lf 3506491))) (node (node (lf 105014166282391) (lf 98964099989532) (lf 105014166282391) (lf 105014166282391)) (node (lf 5570601027) (lf 98964502904884) (lf 5570601027) (lf 5570601027)) (node (lf 909411) (lf 1022420480646676518) (lf 909411) (lf 909411)) (node (lf 3375481) (lf 6493974572352735019030) (lf 3375481) (lf 3375481)))) (node (node (node (lf 335879) (lf 125353251864620) (lf 999903581618815008) (lf 335879)) (node (lf 8560118009301034123428) (lf 810734802801426462) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306155323589) (lf 1026922977675739194) (lf 130306155323589) (lf 130306155323589)) (node (lf 991349) (lf 7674485122781442850828) (lf 991349) (lf 991349))) (node (node (lf 5435957263) (lf 9060728886) (lf 122060555993126) (lf 5435957263)) (node (lf 33538661834773) (lf 102259816349740) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441649815) (lf 1026938371241181270) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227925) (lf 999913475881435148) (lf 3227925) (lf 3227925))) (node (node (lf 5972893717) (lf 125352782102535) (lf 1044957172092174398) (lf 5972893717)) (node (lf 33539064504349) (lf 981880382318870574) (lf 33539064504349) (lf 33539064504349)) (node (lf 107598678076773038304280644) (lf 124809334915092) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211591) (lf 6493974571253223391252) (lf 3211591) (lf 3211591))) (node (node (lf 53328528777233) (lf 102261024309276) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840344261) (lf 102261024309302) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056363) (lf 1044959919931719728) (lf 2056363) (lf 2056363)) (node (lf 3441023) (lf 990883187553255446) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1384581) (lf 95666437783598) (lf 8560262115688654241824) (lf 1384581)) (node (lf 33538124849165) (lf 837756400163045406) (lf 33538124849165) (lf 33538124849165)) (node (lf 43435743043599) (lf 963882478497087564) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147447) (lf 7969669056758351577100) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 112155421147143) (lf 990899681972748336) (lf 14027202705)) (node (lf 134702591025301) (lf 125351037141036) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769429) (lf 8456700000) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244321) (lf 7305586271203111387150) (lf 3244321) (lf 3244321))) (node (node (lf 12550660235) (lf 86869471903772) (lf 127558248792168) (lf 12550660235)) (node (lf 34638576082975) (lf 95665968119854) (lf 34638576082975) (lf 34638576082975)) (node (lf 108203214782563297027211302) (lf 124809469149206) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342681) (lf 6936768486617095995412) (lf 3342681) (lf 3342681))) (node (node (lf 1351717) (lf 8053751836) (lf 1351717) (lf 1351717)) (node (lf 963880284776317062) (lf 125351037141046) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927727) (lf 891816086956720188) (lf 7449927727) (lf 7449927727)) (node (lf 102258473926663) (lf 7674701301061115166742) (lf 102258473926663) (lf 102258473926663)))))) (node (node (node (node (node (lf 286727) (lf 117656804573212) (lf 7969885235038023893014) (lf 286727)) (node (lf 99517145063587) (lf 117656200593436) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436416071) (lf 117656200593462) (lf 5436416071) (lf 5436416071)) (node (lf 1958063) (lf 1022435875286089788) (lf 1958063) (lf 1958063))) (node (node (lf 1384601) (lf 95666438078510) (lf 6789194542823244169252) (lf 1384601)) (node (lf 26941189316623) (lf 86867056377886) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 112158642536524) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986798647) (lf 6789122472035066576908) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220755) (lf 112159246762060) (lf 990910677089189936) (lf 1220755)) (node (lf 9002857885867424759956) (lf 117655797940268) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564376776) (lf 1022395190134030348) (lf 14564376776) (lf 14564376776)) (node (lf 3227941) (lf 6789122473134578204686) (lf 3227941) (lf 3227941))) (node (node (lf 102265185779850) (lf 102258474057756) (lf 102265185779850) (lf 102265185779850)) (node (lf 69823216672799) (lf 95665968316462) (lf 69823216672799) (lf 69823216672799)) (node (lf 131407143297191) (lf 1022413883174158368) (lf 131407143297191) (lf 131407143297191)) (node (lf 3318163) (lf 6936804515414115024916) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 86865042718727) (lf 7969741125347505913888) (lf 1204363)) (node (lf 127005338427555) (lf 810734797835304990) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 918836583800078394) (lf 14564335817) (lf 14564335817)) (node (lf 1071986469257216176) (lf 1022431477910601798) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 42334217805837) (lf 1026919680013271092) (lf 990906278237306916) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 1026907584915603486) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107619411) (lf 125352782102606) (lf 6107619411) (lf 6107619411)) (node (lf 208914994790460) (lf 6936768482219049484300) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 99516071190675) (lf 125353251864660) (lf 990910677626060856) (lf 99516071190675)) (node (lf 31339772813353) (lf 810743598894448686) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675210) (lf 138003474382860) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309873) (lf 990888684574605326) (lf 3309873) (lf 3309873))) (node (node (lf 34636831121431) (lf 95665565057052) (lf 34636831121431) (lf 34636831121431)) (node (lf 12685090977) (lf 918833285265195060) (lf 12685090977) (lf 12685090977)) (node (lf 13282196222757233557544) (lf 846766896543399972) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3228009) (lf 999903580813508628) (lf 3228009) (lf 3228009)))) (node (node (node (lf 122887) (lf 3624239109) (lf 7010609512704666730528) (lf 122887)) (node (lf 7046897705) (lf 8043564129339985739806) (lf 7046897705) (lf 7046897705)) (node (lf 44535388872717) (lf 102263037788218) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 16846143708) (lf 2023651) (lf 2023651))) (node (node (lf 96217938927759) (lf 8926265398) (lf 990895283255083046) (lf 96217938927759)) (node (lf 3691421747) (lf 98964099989548) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 125352782102612) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260681) (lf 7231979437793722482700) (lf 3260681) (lf 3260681))) (node (node (lf 7895918115861830975622) (lf 119855223881735) (lf 122060556173372) (lf 7895918115861830975622)) (node (lf 1414163272303001642) (lf 837765196658720814) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1585320401054597152) (lf 1022399588717477908) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244351) (lf 990910674807488526) (lf 3244351) (lf 3244351))) (node (node (lf 14966579351) (lf 5637586972) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 981883681256456244) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 614443) (lf 124809469280294) (lf 614443) (lf 614443)) (node (lf 3219847) (lf 7969714098252183502870) (lf 3219847) (lf 3219847)))) (node (node (node (lf 335897) (lf 9060679724) (lf 999906880153747488) (lf 335897)) (node (lf 3959775267) (lf 981871586225602590) (lf 3959775267) (lf 3959775267)) (node (lf 121509793800333) (lf 963882476215320652) (lf 121509793800333) (lf 121509793800333)) (node (lf 958549) (lf 6051198665889813790732) (lf 958549) (lf 958549))) (node (node (lf 5436088337) (lf 102263507648570) (lf 8560118009296671146032) (lf 5436088337)) (node (lf 93091568025198314593337380) (lf 102263037575212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068439) (lf 1035947767908532314) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211543) (lf 1044957168736731148) (lf 3211543) (lf 3211543))) (node (node (lf 10805780631) (lf 126452293746695) (lf 122060556238916) (lf 10805780631)) (node (lf 33538661785629) (lf 963865984212058158) (lf 33538661785629) (lf 33538661785629)) (node (lf 134705812644005) (lf 1022407285433204758) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457359) (lf 990879888884105236) (lf 3457359) (lf 3457359))) (node (node (lf 10805829777) (lf 1035940071326973980) (lf 10805829777) (lf 10805829777)) (node (lf 1026932878649892996) (lf 1035940071326974006) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315693645) (lf 1022425979412856888) (lf 7315693645) (lf 7315693645)) (node (lf 8926511111) (lf 6936804516513626652694) (lf 8926511111) (lf 8926511111))))) (node (node (node (node (lf 548875) (lf 126450682527749) (lf 999913476552523798) (lf 548875)) (node (lf 8412526037914533249156) (lf 119855223881756) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 119854821228598) (lf 5973286981) (lf 5973286981)) (node (lf 1958097) (lf 122058407960636) (lf 1958097) (lf 1958097))) (node (node (lf 1138699) (lf 95666572345390) (lf 8560081973902582349860) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 981871586225848350) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750395921) (lf 6443139150) (lf 53331750395921) (lf 53331750395921)) (node (lf 66527500640313) (lf 7969714092754625363980) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013723795) (lf 119852807864327) (lf 1044957171152650288) (lf 12013723795)) (node (lf 34638441930803) (lf 119855223881772) (lf 34638441930803) (lf 34638441930803)) (node (lf 119311374549144) (lf 1022407284762116108) (lf 119311374549144) (lf 119311374549144)) (node (lf 3211559) (lf 990879888481452046) (lf 3211559) (lf 3211559))) (node (node (lf 119859250872458) (lf 117653515894812) (lf 119859250872458) (lf 119859250872458)) (node (lf 12819325087) (lf 981883680853508148) (lf 12819325087) (lf 12819325087)) (node (lf 8781695141208057757862) (lf 1022421579755667488) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473761) (lf 990893083023835156) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1597587) (lf 1026907585519583262) (lf 6936768493214165762080) (lf 1597587)) (node (lf 1035923583082487942) (lf 86867056099358) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1663051) (lf 102260219166778) (lf 1663051) (lf 1663051)) (node (lf 958515) (lf 1044959921408114758) (lf 958515) (lf 958515))) (node (node (lf 79174300680324) (lf 98964502642693) (lf 1044956070835716132) (lf 79174300680324)) (node (lf 8781505959783715618958) (lf 95661135872044) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 117654187327572) (lf 14430134419) (lf 14430134419)) (node (lf 210015244632126) (lf 990888684440387596) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 98966046916740) (lf 8926511188) (lf 1044957171689521208) (lf 98966046916740)) (node (lf 66524279119913) (lf 95663149203502) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832845004) (lf 1022405085873045518) (lf 14832845004) (lf 14832845004)) (node (lf 3227961) (lf 7010609502809062080526) (lf 3227961) (lf 3227961))) (node (node (lf 1288063580436160526) (lf 918833285130780700) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 12416589985) (lf 918833288486420532) (lf 12416589985) (lf 12416589985)) (node (lf 15638257833) (lf 1022435873675477028) (lf 15638257833) (lf 15638257833)) (node (lf 3285391) (lf 999913476418306068) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1171591) (lf 102263641554988) (lf 999902482107170848) (lf 1171591)) (node (lf 15637749927) (lf 783713204634501150) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082885) (lf 981886979791339578) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056403) (lf 5903597691702104670220) (lf 2056403) (lf 2056403))) (node (node (lf 783705509597364358) (lf 125351036895239) (lf 990896382766727206) (lf 783705509597364358)) (node (lf 12148170915) (lf 5637586988) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419557713690646) (lf 981902372954128470) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3244301) (lf 8560145011103226118156) (lf 3244301) (lf 3244301))) (node (node (lf 1253401) (lf 8926511200) (lf 999907981678657598) (lf 1253401)) (node (lf 12685107371) (lf 95663149400110) (lf 12685107371) (lf 12685107371)) (node (lf 811043) (lf 1022418280415428628) (lf 811043) (lf 811043)) (node (lf 3178821) (lf 5903633724897170210836) (lf 3178821) (lf 3178821))) (node (node (lf 122606218043535) (lf 125351036895260) (lf 122606218043535) (lf 122606218043535)) (node (lf 55531042086981) (lf 98964100350004) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941707) (lf 1022420481317765168) (lf 1941707) (lf 1941707)) (node (lf 3441021) (lf 6493992586751244533782) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1106053) (lf 810743599364210734) (lf 999907979665391648) (lf 1106053)) (node (lf 12550758563) (lf 86869472100382) (lf 12550758563) (lf 12550758563)) (node (lf 8117504253868195217548) (lf 112156629172300) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852433461) (lf 7231790286609372577804) (lf 7852433461) (lf 7852433461))) (node (node (lf 11879456911) (lf 1026922976333217799) (lf 7674692308155511570480) (lf 11879456911)) (node (lf 101716973740181) (lf 112158642372652) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076770979996205891734) (lf 1026940570264436826) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326231) (lf 7969660050658608447502) (lf 3326231) (lf 3326231))) (node (node (lf 12416393365) (lf 8456699911) (lf 8560262136579375169606) (lf 12416393365)) (node (lf 11658617006051033448476) (lf 8412697177994545545262) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 8707908163813707907236) (lf 846759199962005526) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3375445) (lf 7010501419716539875348) (lf 3375445) (lf 3375445))) (node (node (lf 11208532131) (lf 125351037091868) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 6443089974) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315497005) (lf 138003474743352) (lf 7315497005) (lf 7315497005)) (node (lf 98959536390149) (lf 990893083158052886) (lf 98959536390149) (lf 98959536390149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060679708) (lf 1044957169407819798) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 8456503324) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047159881) (lf 8053850166) (lf 7047159881) (lf 7047159881)) (node (lf 15906709681) (lf 1022431477373730878) (lf 15906709681) (lf 15906709681))) (node (node (lf 11476770955) (lf 98961281417221) (lf 999900283352317988) (lf 11476770955)) (node (lf 105015240155303) (lf 963857188119035934) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432137) (lf 1026938369496236110) (lf 14027432137) (lf 14027432137)) (node (lf 13872496543862660726840) (lf 7231862344203410636812) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1220629) (lf 8926462030) (lf 999902483717783608) (lf 1220629)) (node (lf 65425170178103) (lf 8456503340) (lf 65425170178103) (lf 65425170178103)) (node (lf 23220412498) (lf 846753702403866636) (lf 23220412498) (lf 23220412498)) (node (lf 3440941) (lf 7010501416418004992014) (lf 3440941) (lf 3440941))) (node (node (lf 33537319477261) (lf 126450682658844) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819341473) (lf 837768491972378676) (lf 12819341473) (lf 12819341473)) (node (lf 57731273498697) (lf 1022435873407041568) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424613) (lf 7674692292762348781588) (lf 3424613) (lf 3424613)))) (node (node (node (lf 172037) (lf 86870479274014) (lf 990888685782564896) (lf 172037)) (node (lf 3288670247) (lf 1035914782559272990) (lf 3288670247) (lf 3288670247)) (node (lf 5302214667) (lf 102262635085882) (lf 5302214667) (lf 5302214667)) (node (lf 679987) (lf 1044959922079203408) (lf 679987) (lf 679987))) (node (node (lf 1171471) (lf 102263507337270) (lf 999895885439959078) (lf 1171471)) (node (lf 11215841098488869093392) (lf 95665967710252) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972369429) (lf 117656200593492) (lf 48933972369429) (lf 48933972369429)) (node (lf 3227907) (lf 990893082486964236) (lf 3227907) (lf 3227907))) (node (node (lf 84022336846697872777953286) (lf 117655797940229) (lf 999903583497863228) (lf 84022336846697872777953286)) (node (lf 11511308765289616048152) (lf 1035923578652377134) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610177982622) (lf 1022418280012775438) (lf 122610177982622) (lf 122610177982622)) (node (lf 3359035) (lf 990896381156114446) (lf 3359035) (lf 3359035))) (node (node (lf 12819112095) (lf 98962489376796) (lf 12819112095) (lf 12819112095)) (node (lf 855787295642878112) (lf 981883680853753908) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 893027) (lf 1022413883576811558) (lf 893027) (lf 893027)) (node (lf 3424627) (lf 1044956069761974292) (lf 3424627) (lf 3424627)))) (node (node (node (lf 57349) (lf 119855693643820) (lf 7674701306558673305632) (lf 57349)) (node (lf 12416589993) (lf 810734799580200990) (lf 12416589993) (lf 12416589993)) (node (lf 112713566560397) (lf 102262635233338) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 6789041407241773760524) (lf 1728691) (lf 1728691))) (node (node (lf 1140973581) (lf 8456159237) (lf 999913477626265638) (lf 1140973581)) (node (lf 837768498751226002) (lf 8053506092) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804653084887) (lf 1035945568885276758) (lf 135804653084887) (lf 135804653084887)) (node (lf 3244303) (lf 990900779068473356) (lf 3244303) (lf 3244303))) (node (node (lf 5972893719) (lf 125352379449351) (lf 999917877283455038) (lf 5972893719)) (node (lf 12550824107) (lf 1035923578652573742) (lf 12550824107) (lf 12550824107)) (node (lf 1859747) (lf 1022425976996937748) (lf 1859747) (lf 1859747)) (node (lf 3293509) (lf 7969669061156398088212) (lf 3293509) (lf 3293509))) (node (node (lf 53328528793625) (lf 102259816349724) (lf 53328528793625) (lf 53328528793625)) (node (lf 97926681115943860034904068) (lf 98964503199796) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1958059) (lf 972874283179769904) (lf 1958059) (lf 1958059)) (node (lf 3359103) (lf 6936723451720333836310) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1646727) (lf 837765197128482862) (lf 8560226086891635212320) (lf 1646727)) (node (lf 33538393350181) (lf 8043618172535514284062) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898083468) (lf 112158642438220) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523817079) (lf 8559955859918876213260) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940557) (lf 102263507894330) (lf 8560136023695180660784) (lf 14026940557)) (node (lf 103916265447573) (lf 117653516222508) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348821) (lf 125352782102624) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490079) (lf 6124994650483552600078) (lf 3490079) (lf 3490079))) (node (node (lf 14564139161) (lf 86866653331484) (lf 122060556337232) (lf 14564139161)) (node (lf 34638576148527) (lf 1026916379263762478) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563847118798918) (lf 1022431474689376278) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227993) (lf 7010510426915794632724) (lf 3227993) (lf 3227993))) (node (node (lf 12013854883) (lf 6443139100) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 8456355894) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1957999) (lf 1022421581634715708) (lf 1957999) (lf 1957999)) (node (lf 3624108037) (lf 7969840199041750106134) (lf 3624108037) (lf 3624108037))))) (node (node (node (node (lf 1597573) (lf 86864371630087) (lf 6494001599448057430048) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 126451891093532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012103) (lf 125352782102582) (lf 15638012103) (lf 15638012103)) (node (lf 1908945) (lf 1044959920871243838) (lf 1908945) (lf 1908945))) (node (node (lf 13624270987) (lf 98964972666932) (lf 990896382632509476) (lf 13624270987)) (node (lf 96218744414351) (lf 981871588641816606) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167571) (lf 119854821228622) (lf 5839167571) (lf 5839167571)) (node (lf 25502318700) (lf 7969741114352389636108) (lf 25502318700) (lf 25502318700))) (node (node (lf 83417800140907063963435012) (lf 117656804573268) (lf 990899682509619256) (lf 83417800140907063963435012)) (node (lf 34638307581975) (lf 8456699948) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853203) (lf 1022425976460066828) (lf 14832853203) (lf 14832853203)) (node (lf 3178801) (lf 6936768483318561112078) (lf 3178801) (lf 3178801))) (node (node (lf 1279055281468375052) (lf 95662746484764) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1564857) (lf 837768493180338228) (lf 1564857) (lf 1564857)) (node (lf 66527500738633) (lf 1044959918857977888) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424615) (lf 8560136008302017871892) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1220741) (lf 95666437472300) (lf 7969822190140798730272) (lf 1220741)) (node (lf 3825541157) (lf 783713200205316126) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 102261024522298) (lf 13758980235) (lf 13758980235)) (node (lf 2007267) (lf 124809469689944) (lf 2007267) (lf 2007267))) (node (node (lf 81604190059559036492267526) (lf 5234933767) (lf 990893084231794726) (lf 81604190059559036492267526)) (node (lf 1450159) (lf 98961281417260) (lf 1450159) (lf 1450159)) (node (lf 12544308436063486623764) (lf 125351037239380) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3383707) (lf 7969840193544191967244) (lf 3383707) (lf 3383707))) (node (node (lf 118207768879251) (lf 1026940568519524359) (lf 990906279847919676) (lf 118207768879251)) (node (lf 1531963) (lf 837765193840148526) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 1022435872199081998) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522875) (lf 8560172033800502018062) (lf 3522875) (lf 3522875))) (node (node (lf 122606352326807) (lf 98964502642716) (lf 122606352326807) (lf 122606352326807)) (node (lf 13356277955) (lf 8043744285419708792884) (lf 13356277955) (lf 13356277955)) (node (lf 909387) (lf 1022421580158320678) (lf 909387) (lf 909387)) (node (lf 3408249) (lf 6789122477532624715798) (lf 3408249) (lf 3408249)))) (node (node (node (lf 335877) (lf 125351036813319) (lf 8560145022098342395936) (lf 335877)) (node (lf 1400875) (lf 837756396002263070) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 1026922978078392378) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121131109) (lf 7969633027961332547596) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214731789) (lf 102263507501114) (lf 1044957170481561638) (lf 2214731789)) (node (lf 33538930286629) (lf 963872580610506796) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415255) (lf 1035945570093285462) (lf 135804250415255) (lf 135804250415255)) (node (lf 3277077) (lf 990910674673270796) (lf 3277077) (lf 3277077))) (node (node (lf 3825475609) (lf 125353386295396) (lf 7969885260326791331908) (lf 3825475609)) (node (lf 4094124085) (lf 95663954755630) (lf 4094124085) (lf 4094124085)) (node (lf 107598678076773038304280612) (lf 138003474448404) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293511) (lf 6789122476433113088020) (lf 3293511) (lf 3293511))) (node (node (lf 10625473221738958618640) (lf 102262634922012) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 918844288368394372) (lf 1026922976333217846) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1663147) (lf 846777891659677752) (lf 1663147) (lf 1663147)) (node (lf 3473791) (lf 999890386807996438) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1646725) (lf 95666572001326) (lf 122060555943968) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 837756400565698590) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322785372643846045710) (lf 963882478899740748) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 8523800679) (lf 990874390789013516) (lf 8523800679) (lf 8523800679))) (node (node (lf 7674638256168252850316) (lf 112159246368844) (lf 999906881227489328) (lf 7674638256168252850316)) (node (lf 103915996881045) (lf 8053751852) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769417) (lf 1035953267077333092) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277089) (lf 990874390923231246) (lf 3277089) (lf 3277089))) (node (node (lf 14698143883) (lf 86869874556956) (lf 14698143883) (lf 14698143883)) (node (lf 69823216705583) (lf 8486529190285791756334) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407277777095) (lf 138003608682518) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359067) (lf 7010555462912068419604) (lf 3359067) (lf 3359067))) (node (node (lf 55528894308389) (lf 8456405020) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035937878814244998) (lf 8053751862) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523735119) (lf 1022425979681292348) (lf 8523735119) (lf 8523735119)) (node (lf 102263641554972) (lf 990896381692985366) (lf 102263641554972) (lf 102263641554972)))))))
set_option maxRecDepth 524288 in
private def p30737 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10410843e180860f821efc04307bd0f9602183e487c7010c1f143e780860f9a1acc69d06b115be2a8856e8ae315442b85299809e4a62907c053241d1ace3598016a54f032c04e92a5813e1782951c51d03154a862ed827104de196494fc4ad095e00ca94ed0b321c20c647f0529b8bf215e294cc0f125294a5e1e283fea52b027c0665293809e014c15551ed8c0202f43b191ed05214a4621e83550bc14a3e02a84eaa51b10c42438480a0cb41942ad901aa5173b2c7d2819320b54a2620e8423078d4a1e7da81931dc5407680e8f6905c6410a8a7cf3922a611ec8a752858042008c0c452838a9617f43439284a4330dfc94147cba4321f2a942c2190af14a0e30087d6a3df19942f286a08e331ec438c5139886a460a898c193203d3ea610a82b305193e8625385168faf1a848f787d69d9f3b3c89c47678f621d9a767c55b22613b1e7d48ecf0326417a39bcfa120a6064c76346a78d4e1cda940c2d70cb149fe132837706811c6e3ec871aa4fb08046d4527b846a372293cc6050b191e663d887988aef17e42bb46c58f761b1403644938926494e929806ca4ef19942f2854906120c1c0fe835b0abe49d635092738f2e1f0c3e74297852e08aa3e6c4d509ba0742372c7c50dc90c7618e87b58f9a1ed431c525da4ba1ba2938c7750db71f1c36d526f95920d7c57347778eee1eec936c6fd03c549ae0818138a4d305ac0a2526785720cd4932c72f0e45498e3ee872d8f861cb23dbc7c30f6e18e2394c7cd0e51498637c86d58f8a1b5292fc77724bb1eec37e46cd8f8e1b328f3c31923cd496e0ba80f90119496607d808ca4af0f2425d46c780da1b1c3bc525580da1254929c6c50f761da2928c04f05611c1e3dd8706a49f256c4af808c831b05dc046418b831a009c0c5524d85860b04046524b8c0e0ab2924d1830cce16e434f524783aa1512922c2d505a6481a8d8c37b24351dfe8d8877e84cf098c13382028ee71f0c3b9473f8e9a1cfa3d0c7b10f4147d61bd91f4a4870b2c1bc83408faf1f5c39b86ab0c6a0d02920c78b0a8548fe8da87c8a47b48042f052198f9a1e2a8fbc54b23ed2e4e90c8b92a47719fc2fc86a8a47303bc06652038f22480a91bc5ef014e46b291ac0a706da3b02919cfa5032a416a918c36d226946e60ea91b8a45f1094046522d84320a4228ac4a70a2948ae37f92298d8e01b2397c7bb0e5d1cce3c387328f5b16142d946bf8d7e1aa22e4c7ad0b91489e30382a8a37712c401947818cce2eea35cc6b90f951afe3eb87db0d7e1ae43e487812375489613585e0a4471f643bf52038a32145c2df9202a443021404481e8a43f0e8c8ac4b93a4362e4a90ec5ff0d5d486e34186ac8f231f5c3ed86bf0d721f243c0921a8d7b1af43c851e580da479419b521b8a32145c2dc862d0d3d48661c38b92a42304340a6450b89ee132a283c5ed24221aa2278c5070112142a275c4f10c9213aa90bc6010d060e1435552158d3e47e4909c67f0bf21aaa2bec54b0af948468fc86a4a41f154c2ab822a8f0b1af43c251a18f921afc3bf87d72341483621a85ff0c5218b435491af0a29482e3e68780a413028c0c184410065481e21f843b006546be8d78780a40b00bc0c4479f8f3e1f72901c6330d5148062aa8557006547fe34086a88ecb1ec43b251fd848e090484951fb84d60ab28fcd1ef0fad1e7e3e1879ea3ef0fbc2be46b18d6247b414651f585960d028f9c26505960d228f8c77f23df1f643e4471d8f621c728f6c71d0f621f7a8f5c2290c1208b28f4c053045218241d351e7866a01b48f2c7310d8f1ebc363430d877e0ffa181c3030c860c328f1c05304960a5c11451e18db61f1c37d51df81be077a084c10b0212196283ec2cd06b141ae325865709d1134626884d70cb141a6834906b080e41c283bd07720fa10548385077882e104c83b50698812104c83451dd8b061a328edc03f02de02328ecc5530b0e17828ebc1ef041a082c3388306a3ab07bc10651d3860e0c0c33882550b65473e02a91cea3a34154205905ea39f0f141fe51cd853a0d548e5c1f504e5472620c841b08d9471e0bb842b00a6093404651c584860cca8e1c18703120d548e0c5250bc104a6083816f0251138e21e85e089c3138c2708658a37f015420f808c815f00f405747058f8e1c121d3c249237d0e761ce83af074e43a28dfc05303de08b28dec29700a6092c117475b8f8a1d6a353c6bf0f921a9a8ddc5170a3218b42dc86a6a37302f40d746bb84020d9c35d47638d060e1c358473b8e761a9c3e486bf0e6e1ecc1a085c50c711cee2db85bb0c720d043db87c30e751c5e082812e8d770f3c33580a70a9215843cb86bb0e2e1d8c8c885c7089946de0bd817f006546d63ec8736a367465c35551b18fb21e228d7c6b90fb546b62438431089546ae2438544a32317bc8c851a986fe180413286af232e0d128d3c2cd0615469624391a389ee15022b5c5510ad546862ff84350d5218cc28a519fa3021e228cec3db0065466e33485ed06d21a828ccc6ad0d5e18a42da86a0a32b465435f87c90d4618a431786ad0686465e3ed87398f9a1ce28cac7370fae464e1a186350d5946460538280a31f121c2a0518d8efe1e0435f86b90f921f6c8c5c69f0b6a1aa28c4c65d0bd61a828c3c2cb068d4616169822ca307128428a51818fb21f5a8bfc0a70339) (ReplayFast.packedGroup 6 0x1b9a9d0c0eb01694e7e30086aaa73b1cac174539b823a0ba29ccc51d0a594e5e32e86a2a72b0db49c9535f893e4d7a9c9c66725894e462f39374a71f1b4436f538ba4524e2a9c6c6770d594e2e3bc8502a71317ac35253878b7e146a9c2c7e10fa61abc35685b50c521a7a9c1c67726e11ac630086b0a7030804336855ea6ff0e1c90d537d87124df297dc4a125f54df630086aea6f7199c351537984020b9a9bbc4a10a2d4dd61e78560a6e719749b8c69f23f21ab29b7c68b0cb14db62fa936b8ce215aa9b4c5c30a354d9e2c99282a6cb17b434f5351871a4d429b1c65d0d3d4b7e33492dea6c317fc3b1535f826a4d7627c84ca84ff17b41b6827ea6b719a4980535982ca05129abc79f25051a1e2a586870f6d4d563c886ac8f8b180c3e25353886a14629a8c26b26094d3e1b5934d8cd21a8a9a5c7870d290a3e05e8603051d4d262db869ea68f1b243e4522ba456077a9a2c08b010e1442285c49f0a154d0e32e92baa6830b2c1a1533f82d6052a99ec0f308e14cee126822ea673020c04381e8a66f0864861523d830a060c1aa923ca66b47c428c53338666499415d5331859a0c1a997c3ab05514cb680981a51e914cae0b38144a64317fc90e848726424a32994c0810a211eee33392bb23e21eea97dc67725f54c9e1648346868b098c1a25325a33e150a991c36d0a0d1ea61c087a8a64306a42a2531f859a196298ec263068d4c6e3e5854285b71dc43c387b7097e0b6c34a5319882a091c929d25309214c5e33b865d25e94c4e98987daa62b1794332869ea627482c28c5311813a034a987c097015d4c3625092faa6171f4c378819ca613199c34084f7260f4bfc2a1530586e241f2966c38d25994bd68c6851b0b7216fc97a5303a3f21aa297dc6672586463428d87db25f54c068c69202a5ff1e2c3c492fd8d7246048c552fb8b7e1aa216bc02905ad4be62c983e90b154bde3c28516a5eb1aa4979c7db25e31ae434f52ef8d861d242d152eda3f21a82975c6090b154ba61df83fca5cf4aec24392ada55a1f4a972c6a125c748fc1a152e1849e08a296fc36b0d414b7633392baa5b70f443a5806ca5b31a443c987bc8c731e1431c52d78d721efa96ac10d02d20512969c1770a214b4632f85950d2549069619240a59f0ab4157826904594b361358358a597026c06952c981ca4b1e3618727057146562f39194a58b17b4350477f83aa1dfa961d20b0d724922960c13b0dca1ada95fc09b01994af60868186a2ff07548bf477f8a2e1dfc2a152bb8bd61a7a95cd1f10d454ade13292b6a54f17ac95391f10d3d4ade1b286a1247e0d1295ac0f101a14ace27e8540a56303ec0f452af89aa143a956c6bd0a814a9e25384330a354a6e21a851aa52304340a2526b8bda48528f9c66109fa1a428f6c6c30e4e0aea8ebc4eb09d212bc0a251c38956149a8cac3cf0ab91f6627d86908f8f03bc06847c584c217223e1c5950d211f0627c86908f7710cc8c147b9839a470a3d9c69d25211ec602792a68f5f01048eb47ab870647b23d4c36523291e9e2a5929a8f37012493545778a9615da14bc053052d099e01c82668f2f0ddc8f9457b8a9615ea2aec5490ab9047e01b811e840b00e410242038072080a1e9c03b07a50f4601d83d087ab00ec1ea40a9806a02a2055c035015502b601a80ac8277012409d4139809204e209ec049027904de0248136824700dc09140bf808e02fa061c0470185030602380c0818b011c062421d8096087210fc04b043d086e025821a824b00dc09243d780760f5a110c04b0441048601b812087e701341f943f5809a0fd21f8c04d07e10fde02683f68af3152c2bc46c98fb21b223c9c7d90f351bd63ec86f48eab1ebc3aa47138f5e1c4a384c7af0e111b463d786d08e4b1ebc392476b8f5e1daa00bc7bb002d1d4e3dd87a68e9b1eec3a947118f761c42374c7bb0dd11b763dd86dc83db1d340f646f38e9a1bca37bc7930ded1bc63c986f08b931ec42e447878f861f02395c7c30e551dc63e187708eb31f0c3cb474b8e961d623bec74b0f551db63a5877c8ec31d2c3b647518e961d823a4c7870f511d163c387488e4f1e1c39347158f0e1c52385c7870e151ad63e386b48e831f1c3a8470d8f8e1d02359c7c50d651c063e287448d971f1438646398f7218e2364c7b30c7107b638081ec80db1b2c03646c38d9201b2360c6c300d91ade360806c802f1adc00b46b58d6a005a2afc5490abd15862a485608d7717bc35d529780aa4a5a94ac04f25294a262aa9288a4d301449345239809e48e293cc55324f147a612491e8a3d7014c8f552ab81ea02ba186c055061948460289210a55317fc8ff507d8d3a41f28eac24923a9473605091cc825300fc094422980a608a2115c053045508b6029822c8463014c118440180aa10021ffc05507fd0ff602a83fc845f014c117420d808208328c2c0532309149e34d8526816700f405941fb8aae07ea1e3c555078d04be01f812e825700fc09540cf809e033a069c04f01a516462a985908e2f00fc38b414780a2051a0a4c05102910536028814c829701440a540d1809e0342065c04f0195033602780cc816300f405840b5807a02d2096c03f025905160288144826300fc098456d8aa215b22c7c5530b1d16362a9858c8b17154c2c5420b8082082a109c0410425083e020820e8423)) (q (ReplayFast.packedGroup 6 0x36946f082e51a9d541606c8d3caa074604356550182a253fe0818136a9c30c4c199527ba9c249ec6da54fd82c205646ad54fba4521b7c09054f9a4521a3c3988336a7bb15442ab93dca9ef05c428854f582560c1aa79c0e901b634f2a78c5510aaa537aa77c16d27ed53b60b28105025553ae18c8b8ca9d353a46a982df1a9553a617082e31b51539e6de82e11a995396701853f1c0d538e23080b0a9c3090411d8da09b5b00ec01c8daca7ff037c0738d2093cf1b1436086cf0db64ffa4f2c9e70b2a2792a6fc46707c932c66588cb4a9af535c68c81931aa5535e0ca94d6a9bb008403880b0a93f0be4a4f54db9c6e14fc72054d98126033aa6bc1971a1153566ce94d39c6a14fc71f54d19ab614fc6ac54cf82ee533620e8510a99705b40984c7198ea31cc2ca8c70a993041c09754c7826201cca4c54c58daa02faa4fc5510aae527aa61cded0d1e38eaa60c027016136462ad8d90a97f054c09c54bd8eaa1baa6bac04d009235d2a5dc0e523d932ce013812c93f327ec2ca89f8996315442a98cb30b2a32c2a5cc6470ca6154c2aa83ff09dd52de21585b2a96b154c2ab822ca9673664719853f1c7552c62a8855704aa083aa57c5510aaa0f8a43cc28710f11fc63f887f5011952b622d842107c152ae18c8d64a93300fca4c54a982a221e2a53cdb51ac60b8c6f954a59a4a064c6ae548d8d8a5232a51c0f7093552860bf817b2401527e129820ea93b36246c182e31a91526e7168e3f098e35f2a4cc107012a48023d6c41f0f591b1e3638500a92f1b0c39991c4a92b172c2e882aca7fb05ac9fe47ad849e1eb24abc68f0ab6255aa49c3bf07c552462c4822ca91f1bec36d811ea91b1bf40f0548b849a08b2a44c10502ca0522a43c1ef0415520ea418289290b0a2c8595483a9060a1478f81cb21e9520e86481cb1e315206169826f06b151fe2c892e10b1551f62b882550ad551ee0c08144a67b03ec99e54798be6125c1ec8470a8ef18941db547589fa19dca1d8542a8e73c447e581ab20b946ee2ef826f2376149aa38c1352029267e21e85269303269c4d4899f0d722684a1a85ed1301267e33b87db133d51be9569434a8db073429d499f933e1aa2920c4fd24814bd634084a725e951ae97686a89e1306ac78454698d3e519e96b8690a8cb00b41145463826a3f2aa30c16902951e4e3c987c8a4db1b14936545f8f0e1a42a2ec7c9230248eaa2dc7c9236a0d1aa2cd211026a3fd2a2bc6cf0151515636687208e531ca43df54538d5617041a054518e561e1c3db82e9096e1a52a27c68b0b15513634784ba84270954109499f8bfe267aa25c6770d5151263258304a8870b34a215447887a061423a846d288b03dc0575443a34e0c140b7812aa8834604355543f86ca1a92a1ec66906be1a82a1dd19f0d5150e659f943786f62cbaa1ac6670d3d04460168027027e484a087c111021e1962a19c2692863089c30482a888ef12e4237c103024511ae23b85cf08dd116623584590bc1004e00983d2a85f047c199942d8e661b82a15c16d025550a60b4824d0679509e18f8575043d158e01a80e30d6d11762b1845d07c115fe2bf83fea84b160426d8400a847037c01a804902061b0436d941ca84317442ef8472a83f05cc076922ea83b064c09041ff83fe0f52a0dc6710ae11b4e20f86d2a8331d44377541789720eec1e85407809a012480548798d861c9c15b4873911a21e41bd88728e07501c3815415826e004410d54138b9617542394af7a82613f427d8af6a8272bfc27b8b06a82305d4287540f821a49a2a06c40b0d89118e19c83b688a7114c23185e0a817057408184c7027550260898095069a063aa03c6cb043950162b483e2a80700bc1fe5401820604828e8c1f3041d0c0612a802d02120c042b3c567041d41661248228a0ab415482c91d108061442369c58507fd01a6034806500d6080c38586e10da64ffe08f800b01514e3e0348065001a00449c753fd89ba05229fdc0830b654fe62628508a7ef041c095538f81524e3c0905055881e414c209905720b6116c20b905f081e414c2049055077e100c9f483e0a7eb13941fe53f3814206229f4c5a907fd47468e89059081e414c2049055077e100c1ef91d120b2103c829841327d14fc618c81eb043d4fbe9c780aaa3a3474427853eb8102126a9f4d05708b6416a8e8d3eb20a613140b58fc302e23d840818177207a01a4035840323a2415c203841520aa417c1df830d07c616142ac85692046406418c81eb05c604ec102870b0dd9474630f93e923a1030e04880c2a7db020428753eb881a415c208861f20bd4fa626a905ca7cf15941f153e5812603ac06653e38d564f868cb8340a7bf03dc05853dd84a2083a9edc25304194f660f58205043e15642b985b2a45f010c91753d78c022db29eac5b50d554f4e06d80d920654f4607380dd1e094f3e2098e36a79b1b0c2d3c7490b4d4f2e81b93c9a20e14fc8814bbd977a4f1e5eb866f19992ef6330866317794f1696b86a2a4274a7c27645778cfe484c3cf8576a787192c32b84eca7831e1c3ee53bf83d6080a9decd6305ca36d29ddc3e308d92c162f285ed16091eae10c87aaa7730db49dbc5ed0d494ed618c8290a76705c409853b1810a07a29d7c4f7023a4eb624f84bea75703cc05a53a982ce052a9d3c0ed01a14e9608f93a38db6) (ReplayFast.packedGroup 6 0x5dc94e85a90459549e202832721d5042e7be8151006e042c878832721d613c41dd842b0092019c08080230036131409d948f0dce1bac2b98741245203540468175205e16cc06f80e70ab23a9c87783d3088a528aa5ec4c509e1523e09d9419a8320fd217dc2d10856009c011801b005a55ec17d85b3253e4dba193c02f2809042e016802f02160c06a0290ea8217502c37386db02a2523c23b855905b2083a084c1510092019c0138429084a43bc87585632a4e3a9a033c02d046601ac0868fe10212438411f8247211243dc085841f0856109487690f121d60c047be806705b20c9c1078559291d0c0608490e1048e43dc11f9089047242cc119802d1b9e3744180410b8212438412390f7047e422411c90b3046600b46e78dd102160c06ac28300821704248708239216608cc016810b0459523e25c83bb281652f41ea410b8212438411f9089048e43dc11c90b3005a08cc08585830ace373c6e8925f8226045432c43dd82ea54b2085c02f0212438411f9089048e43dca0290eb1efa08e4859810d1fc20b64168830723a618ec320858521da019c87884f12b1e13ca084c10d1fc200bc6e78dd124be43b408482d905a20f740858f7d2a960c2ca0290eb00ce43c4abd84d121e9019e1dd806b00ce523c23b84b90ab21b7c3aa83d4aa97042c7be83dd02120b6492f90ed021a3f8401786712b0643aca4790f102ee0bf6215851082170f7408482d1046600b46e78dd102160bf4aa586592b0f42ccac2c5830459523e263806b00ce11dc25c86d90dbe1b8c3ad87550eda561c28043dd846600b487b824121120f7410653ef836a4f921eec02d24be562c31d83dd0ebb17c42b543dda1ee0904844810905f23df416c8101004e1d74042842108460f7487790f101623a9cab8806700c614fc0c9948f03c51d76016925f2b1608cc87b823b216608b4120908902121d74345857305f23df416c90ed021a3f84035806700c60404017850d07be43c422283b3205e4fbc753954d88ce43ca9f7c4c72b0a064c1fa811f001e4fba3aec02d24be08cc87b823b216608b42b98109021a090484482f91efa0b648768fe100d6019c0318101005e0224040817702e60f7c878902f088a131c10b8ea70326047c36c86df0eb61b44aa683f4842f009c0574109846600b408490f704825662084d58d24be43b40868fe100d608cc016802f0eba43c426381090ab216a411690b3046a4224a0290eb0776566c7be84b907aa1d3c3ad86e507ea085ca05559b82de0cf2acbc1a32ada55caac2c7510dde54940d381ff873e43a2084c10d1fc208cc016802f1b9e37441079089046a42cc11685730b0604247be81ff2b091d760bb833c83ff0eec03584c707ea1d7436d874103fd563692f90ed021a3f840358233005a18ecac5833d02ee05bc8788f7d098e159c8448235216608b42b986730ab2159487583bb09720fd4a9583d4ab1708cc87b823b216608b48f5858aa9231614116525fab1a52447be925f2ae15246119802d1b9e37440b78109067a552ca4890b2a4bf5634ac590f10466009c011801b005a373c6e89597253e497c859822d0b0a1a2c87b865904820b44accc20b2111497eac590f12b2e13140868fe100d6019c031802f047608d487b9089280a43ac25c925f0a7e187c877525fa4be0782acbc10d1fc2019c0318233005e564c0f086fb0db6500c0448419067a43ac16c8476ab2714fc877841b07f95636ac582332b1a0cf404495932805565611490b2ab27190431d810d2b1e13b2ac8d2bf1e3d563e9cc90f283c3078c0f081932aaa3a9aac6c6410c76373c6e882ed0ce2422411a824121661eb487b558b82ee1074286958989aa43d2ac3c06b04660eec1f883f507a215cc24385b3085243ba0ffc06b00ce11dc25c81feab0b43acac1c42507c5560620f8400aaff03ccabec467016155ee0bb957988561432abbc0230036108492c51e1823e47840ef5559aab23c7aabac0f3015d55ce0668f1eaae30ecc817556f888a111c0588ea6aadb0694ab5c10d1fc155a625c956787be43aaab2c3bf08320f7aab1c68f2ac30ecc870555f880e0fc2aaec25b011953fe39986eca74705449d194feaab706cc0a55559854643a2aabc1cb27c955560d181a527ca3c7aaa9c10d0291554612a91be907320f441c808caa9f109c287554d801e02aaaa5c239046a438417c9088aa9302540575547820e545aa06c04d2819551600d80230119550e00c802101195506084812a85db0bec1768658a85b071ca9b4125a85a04929fcc04902a21adc37293f9027554fe213953d89aa0ff2a9dc46707bd4b6e02683bb25b554e6176820e85df096c2d94099825a0bbc17e8658812f025c04c85e0aa6f136499f55358ad20f82a02c4252809521e1249486a9f700dca7d5533806e057420994faaa630724068552f81d602baa96c03d01e60232a95c7410eb954a632e86a0aa4f100c042874f282e11140585525898e04e2a70c23929c1548e20f8585252d497e92f8500aa4305ac26c8146aa3f1b0c3998332aa3b1c5410f551b847e0c5419955198056033aa8bc1710255545611a81eb04094e8e9d18120a91b0394a465513893654462f98474a5d31064974550f8076103c914550d88b60f7aa85c4c71b01542604d9200a3cf387c68d8de31b7e35cc123803501be057c8f35507a9d2))) (q (q (ReplayFast.packedGroup 6 0x43b487a81b9021654b40468ea701aa03b42b18f1f0daa11ec04880c103560e8c874410b82ea4ec2084d0f5083a05d495740b9884e474a00acf7d02b643840ac9570801f3df4011800f002a05640ae902f07ba43c200ac00f021202e48448f7d002a43c4215851100460f74817842b2a4e00dc0338101005a05ac0bb8fe121c20b8c08f86d90dbe1b8436a86e50d961c2439983012a3643b4874810b02225564114922905060a8c78f956d018a0fac3cd41118202047c36c86e5205e555409b410ba1664a749ec4015801e549c0848f7d00ce040400d802f0216048436c86df0d961d54088813f088a5534875840f2a1e505c1eb83d121da156400a841f237e1eb42d990b30ae6087410f828307e240bc06c94d91e3d0fc60b38173253904fe7be81092a4e003c017810b29820446033810101aa03dca9990ee821712e487590f3084a54ea007cf7d0212549c753810b001e0fc4878815d0aca0404090863b00ce00bc286813f022253ec20482fb87fa43b2088d54521e2057406f80d7205e3c7c0b3811105f643b22b2c0670202100c214954b29f504fe2628ea7021604240808f7d001e0fc4878815d02421b6437286410c761434aa2813f1fc204e409d84ef034600b495f94911e3e4a74ab68173205d1436080815d02421b7ca938067005e0354a99950f21de43ac2b2849907c10fc6a9380670202008c00d802f08564f9c875810d1fc205441f8808d0a1e0354a7d84052b1243b21f8c15100ce05d4180902f21da1014a11400f9efa373c6e8800f02a205740ad8fe121e24384a9e810e801f3a9c08581091efa0404011801b005e048400780d501be038c06b902f21de3c7c21491d3011a43c40b382fb21da046c08842fb9fc21b643728101004e54940d180cc8223009c011801b005e0ff406681c10221003e753810b021204047be952701724224033802f29f6100c007844505f6103cab342fb9efa02e484481091d4e042c00784452a4e040403394fb080600bc8789567005e101420693e921d9003ea93810100ce53ec20181210dc21ccc36f86d1004e008c00d802f1b9e3744055800f01223c7c086811502263f8432c82fb21e25094876840721de03c4046817721c20b8ca8d90e90392033217dc10100ce53ec2018121006e00bc1f890ed023716041ff410baa4e042405c90891efa00dc0338101004600bc08590f102ba12e487590f3084a0f7c222845b21de038c20992290d821b1436f86cd0ed2047c05582e30122438478f941f205e14fc24a410b821202e48448f7d21e610ac0858fe102d61432085c151085600dc08094bd205e037c085811f05c64b4c870410b809210ac033802f0dbe48a418090ed080a101c875950d21dd042605c90891efa042c08d811d05f64efc75390f3021a04540898fe10212511487894bd82ea1442a22c109009200dc033802d005e373c6e884b92ad243ac22d83e321de15642b280e30826196436087052a2a561a9dfc027004603cc05883dd21e212e4aa690ea87bb10ac1ee42fb823600dc0338101004e00bc81781931d4e43cc086955f1fc20124084955503c243c4a9d90eb288a43bc20692290dd652f4a5f41e1897255a423390ea82173df401b80670202009c17d810d1fc20544085902f03263a9c8799555277e43c4a9f90ed2abe0784209840f21de43ac22d93de83c30544024803700ce040401792290dfe1baca5f84c52b260782aafc0d501ce02d423090eeaa7f012420484c72a4a1bac37792290eda077428053bfa05e55540a88049006e019c0808027005e54ec875830121da10149df80b10102035491486eb0a1e1314a5f53bf880a111423092db01ce43ba085cf7d05f604347f080b921124efcaa2810b01f643bc06a8151009200dc0338101082648a436f812305c655829dfcf7d017204347f0953f1d4e43cc0a88049211200dc0338101005a05d40b990f121c20c0c17181230dbe1c24aaf8203277e005485983f1292243b21f8c40907e1557e03380a5014e48a4a87841321d643bc22d8bab09fe2eb2a9fc0272ae90beeab58109885643c40ae842521d6107c87683bb085243bc20180850202009c26381090eb61b94aaf952508f60bea05cc0b92ad554f626f957aaa4f00b4026804b21da5244859450d8a1a136487a43278972042e28890f0817300bc08590ed064e43ac05c840f081a43c49f4d0ef2a7e43d21e5c0910326019436686db01560f2ca0e51d382ea03ecaa240b9821643b405c8301883e0886017953d21e902e608590ed21e2088405c42ed81020cf2110c41f005e4fa205cc10b21da0c9c875841f1efa05440248133006e019c080802d041e0b6416884770db21b7c37286cb2452035417691d30ae61614859929d026e08840d180b92b210bb6016820f083e00bc6e78dd10b66160417684af07f9042e7be802f2a4e042c87880bb0601552e07190ee8177131c0a88049006e019c0808027005a0eec25c83f108ee0b64107855907aa1d3c3a0875b0dca02ec36043f1898e01240338101004e1b6436f875b0dca48a405dc3f12a4a035405d82fb834655ca085d52702163df40a88049006e019c0168dcf1ba210ac19390eb0776556435b954b0eb6083c16882fb23a615cca5e83f4aab304cc011801b005a0354046817702ea438494e902f062a08a406c9558aa9710ac01685110266) (ReplayFast.packedGroup 6 0xbc26382fa8173024409d4067817640bc05c806721c102e60ff90f102ae02ec817800f020202e409c81a3267102e60ff90f102ae02e406186ef0eda1b9c36d800f0202088409182e32112095487b84170d1e140a110c00f011600bc25c9569085a43aa0ffd345001d07860da81e88277035c0554067873a003c12690b304a642240f5825b21ee022c033802f063e04ec3768715043e509c2b983ff21d904ee08081e1027502e687780b903c3054406141338bea15b205cc0b90187041c7be40b9817640bc05c80bb205e0124007808701060c04375803700ce030c91490eb001e022c0178415080e43dc87683ff0b56560a05dc049001e020c0338027005e054c08a8113020e3df401b813321de039c05d92290dd6565c3cd4133820e3df40a98101004e04cc0ff94bf0dce1b6c090822103c243aa110c00f010e022c19341e1801e022c017842d07bd04260f5821a818700ec2069228801f041c00740c1883a023205dc403082a101c87b90ed1b9e3744206841321d643c49f394250cb102e611090f4801f04340074015809a49b2007c00f21ee02e48788417002a3df40338101005e3f8402480bb018243ac25c94fb0186131426390f521da0ff420d83d721dd030e09086e30eda1b643728417053a1e6c280868f03b255c487040c181763f84024800f21ee02e48788417002a3df401b80670202030c060902f03c2048408486d921de1b94099879a83c3105c1ee81e107d50f76024803700ce108487780e707b907868798417006e019c017956903c2111422d8ea721de037c29f940d0ed212521f5d0f3082e012401b8067005e43b420c956503c2116c75390ef01be0f7629f926c818700bc26284c721da10641fe40c1804e030475380f307d5030606190ed083202ec7f08049001e43dc05c90f1082e00547be803700ce040401783dd21c205ccaa280d501da1b04a7d8f1f0d9a03021eed0ed0832105c01b8067020200bc347829d2ad20f8c2ac83dd21de10b622d90f287bb012407193cc853b04849388502818702ec7f08049001e43dc05c90f1082e00547be80670202009c01780c3053a502c37386e50db60484879957d1d4e158c877842108b655a214ec29d07ba3a9a1fbc75100d90f767be800f21ee005405c90f11fc2012405d80c3042d0a76016800f21ee02ec7f080b921e200547be83dd04520a7407180d721de3c7cabb82a302e60fc6874831521c10a7602480c3082e00dc0338027281a1adc36786e50f3643cc0d1829d2ae50f767f090b3253a0c7c1ce429d812202ac87a84450223147429540c3882e00dc0338101005e021406a80f301da5034a7d8ea71e3e1b3c060d5690122111405540bb9fc2012400790f7017243c420b80151efa00dc033802d018243b42638111205e02ec875829d01aa03cc07680fb281a1adc7538f1f21de1b5c3ad847b01860fdc14185752b2902ee05c90f1098e003c87b8417002a3df425c83bb017642242ad83d50e821dd4ab18502853b003c87b80b921e2105c00a8f7d00ce00bc14e90ef2aee10840b990e10d1e43cc22d956907c2140c2ac85a70ef50a7600790f7017243c400a8f7d004e0f7414e8ea707d755f4879429d801e43dc05c90f102e6438434780890092105c00a8f7d006e019c080802d005e373c6e880e30ac648a487986e50ef204ec28183f1062a55a48f5822921d21154232829d0bc10f76024841700ce009c879957d1d4e158c37283018f36068c0f44111a1ee43c420b8027032607fc0888ea721e610b4042957c81833f8401380c1010a106c20c90ef21d655bc87a830107af039c110902e860302e48788f7d0972012400790f7082e005401b8067005a48a436086df0e8211dc1eb82d90ab2156c10790888213039c084422181c603747538f1f03824f92060cfe10092003c87b80b921e2105c00a8f7d28061314088902f018243d2088c03700ce009c017819303fe3a9c87990ef2abe0784084c53f0d8d0306a0184c51fc2012400790f7017243c420b80151efa00dc03381010046006c06081390dda1bac377873324521db406a808d02e643843478503023a0cda060d0f303463f8408992a3259a0e8c87481ab274e3c7a05cc0b921da107411040b9aad6009c7be80b9205e030487781ff084e00540808023003600b4099810901aa5564046813702ee1b9c87086db0221042605c902f018243bc09980271efa07fc0844133834604ca0ffc1931d4e43cc09fc0f729c504ce013956d1e3e042e07880cc818303040d1800f21ee3df401b801500ce02e481780e7281a1b5c01690f50396073478f90e908f603141418229290504260268067001e43dc20580151efa00dc05c922b205d03060268067001e43dc20580151efa00dc05c902f01ce48a436f802f01820224040817721c2042487581330326042a099c0151efa04040168111823e0b64171959882173a9ca9d90f282133df401b804d001e43dc2058067002a039c3608741004e0422060cf7d006e013400790f70816019c00a80b9205e039c3608741004e0304aa2842321d604261dd956f07a6003c87b802d0ab2156c106908881830214ab590f5001e43dc2058113017240bc0738f7d006e019c080802d21e64a8c966822927f204cc859929d063e07fa05cc015001e43dc0338023003605d405c90ef082a04347f080490212)) (q (ReplayFast.packedGroup 6 0x566621a9598abe30afc153525da4ba04f2af7c5ed0c020c029ead3d50d3d5366a6294d90a4d57b63e495eba30246d4a2955e98d3e1a8c2f68ac106d6264aaf3c5ff0d5157962ca87a6a70316549c055e38bf215f290cc36304c617b490c55e18bda4dc2a67c4ed299e13caaefc265068d525e1219496a5f30d9435144c98cf613e424f87730f0e132497c87c0a7270d8c9c955dd8c7e15448ea83048eb3179c3ac55db84c6490aaeccaeb162e17ac9c155d7810a02041ef85112a795586ab89560abab0bc432c46bb990e33dc50b86bb17a1574e29984ab038a13b29bad4ed09dd3f8e020803f06151d6619283cf0cc21d643b89375232a07f43478303022e130a0a3c165028d3c868188fe3034a3c82ae8c60125d9573eac987cea71f18142d4938f0ad5572e30095caa88351043e44a11a62a2842ae6c1d10136033aae5c5ff16a957263039224989f313c97d8c58ab8f108c28844ad89da13ac25683feab8b06140c19200ab8751443e755c1869e1782adfc5a90c4d56f679b8fff034a416a641c69f262a17ac64153a5820605449d255878dc2561aaddd55528fd55c602180410ae15586ab09570ab670f24ad952578cc21dc43c386990d2a164c31992570ad556e60388032aaef127cabb55b7893e4d72adac43d08e556ce3b884baab6319f45f1544da32a0f3ca2655af8f8256b6acd84baab57025c05953fba7f6189aad4d5650ad5569e0538ec106963b2a39dc2cb0cce1ceaad2c6d90cb11cee24f873aab47156c1e955a1882a1b12acfd05b06964132acec11d1161566e2c983c90ad5566630185c88e771a2439d559780a601542c8421b84361c4c3755595811608aaac9c67d058e51429d2d3a5026d1da63b4874d07a5561608e9584a50300bc0189280ab23031c07f558f8a9617ec2e447af8f5e0c0aac6c4ab0cb1562e01883db28f91f0633087c0aab31984aac5589812a063a3e0c67b0f81561e92f818e8e8b53148db46ed8e8a1bb2ac2d4c91f1d55de27c84bea8a31984a28557384d2089c0fd5571a83655c42b6535d8cf64d72ab8c42507bd0646017819089c717cc271556faaca15baab6c68b24f155ae07a80b0aad33e6c7608193209917be2f785c8aacf06648264ff19ff6069479a4f2da0863cb47f855639d2606647b4552782de4fda234c6712a4d115e22b84690bc139de0ca81971ced549e2fa856b2a4e15b2ab0c209006554d6a3e953507bd48160159204aabf0f041ef55598cf613e434a555580aa0fec019554f81ee5522aa6d2bf054d552e1138032a9835304293553f81460254239553da24e3e3c25c911eaa77014402781d0a47315442f0843d0886110491c83df290e15c291cc2a924720ac2a9cd4870b0615b2a9ad47d01161094a99c20b0ad954be23584730086481aa96c4a10f69549e104919ca8fb15c4a3e820aaa4b441c7c184b921f953d633b868119694f6e16694f5020e469c9ed8306a9eb0b34a21820d010e094ca7a4fa98c0a189c7d49278a89318eca24551b86f60e045314147820a051aa86c43d0be648f257fc9fd18ea029c57f54e38bca19942af54d9888600caa62c4b10882149a219c433266a4c52a60c6530bc1490e350923f248552fe39c8348a97b165494154938d4247e49bf5491a33647e49be41af8c0202f40d786aaa90700a40168188a8f3025405952eda5da1aaaa22c3290cfa1a4a91ec69d24790f2e0ac83caa5b7101496d409982de02628ddc271237550be0ad942ea5431a7495051b38d0646caa13c08127ed0cd60b18334a0b3105c82c43018cee0c029acc10526b14d7e344935e8f5f09243d753b185964ec22c0c0510b0150960dc81e8a83b0564a0e52d18cf24b420f6c54f03d949c60b59270a1670954859445d885211722b3c2550acd508e0ba954ea83f094ca9c5417884a54d2a05c24f2921500e21d94788aff107c2bf53f588364fd2a00c25104194f4e06e93d2a7a303a49e847a78cfe1e9a3cdc1510f350a5e1258296a7f3036c15c94c50e3d4fb6049952ea7d31064a4953e781d653629ecc423295d4efe20d9296a3d307bc8f4430d88320c328eac04123a946ce1bd91b323e94ec6131837b06813cb60d28f2c8db30b4436c53a383263e1a9c7d5650b154dae8d786aaa63f16d42dd93e2a54b17b457d418d84ae063294ec251041549c626f814882670f7c09983e2a4b303dc05a51d383864afa19ac68f066945b6105936b041943de13682a5254943be12785830b6543b607890eb83964afa859c569041d416612381630d89085e10b812a9ba300ec3a686c500120f423aac0f52a9101a69c780688e6703dc23080b48e130e4415346f78e4a1bfa377c0f1019d1b8605180a10bc11b6616780328da300c410646af83de41622d5c0f10935169e0c180328b03059c92c45658d3a4c7a2b1c4310891143627e86950c6612ea23bd2df058e4d1a232c41b07fd0abe04293ec854f0abc2eb82a688ab1f8c35743eb86c627720d7c3eb035d10b607692be87d71bdc3f043dd857e492a1ebc63b0c960c1a1cec02b005e061a193c3b50c4d03ce079954886031974a3542fb9e9245d423d916c853b18142c542218c0a189a0ffc533238504ee08193a282730544a0040c3a4521de428240bb8be215b2033c68f05c62f0a007d56b00ce003c04584c5010e02ec28790f08177019c262800f0116) (ReplayFast.packedGroup 6 0x9fe2f8828107ce09fc5098357152e060452c86050b521a2c93c858b16f31abcab74a978be2154434e843d0302296430295c094b319f43308a11942211da509c661142e2f44441c329058e4d3c08e836b10b74e743e7435785020d5c0c18281030252041f385f10cfa198444186430c964e3c23b925726b90d5e140867d07ce19840c18181030a52042f885510d3a220c32183572ae2216a441c18529020d642eb888314234d744a7c7db0d7257a2441c8831bae11da42dd58b09c600cc30580752a6509fe2a882810d3a0dc4166867129020604619823104fe285c5be8aa3162e33ec1b68383266d09fe14083710ce20b340c1944303fa520434e8551186608c483e825f0302061433e86610da614c423b838526ba4b2caec90cf0fbe3cdc10c82870e3209fc50946d38ce255c423b935d0fbe1f6c3d086b926ca216c589936708d111de5248ab316f20e1c93543e78be2154434e935104d60afc30382a9055a57242208181252a4a6404280810c4e48e428886d30c7614948eb434d8cfa0a0433083e7069a13c44a78a1119ee336450b85490bca127c27c869f08ee1f3c5e887870f6e0dc4aac830f162e0db48994a11942219f45e64a1185020dc4a4093db0c82060483e85df09e219f4508851d288e0e149ae91570fb613e435c945d1405284629e8526929f0d341409351057e2ddc35d8281057e2ddc1358607055208549a88a970752060450887cf0ee62964163894e942314c43308bab14220ca4ac24b778be610f49b74a97850209ac15f8607055208549a8869d0cc24b340c082c50caa138c52c87cf1905296633e872d0ee61e1c4a783292ab20c841c38a96929f2f049af8a5887cf19f41408ceb19ca28242a493150f9e1f241f39181178e4d749a88b6c869b0a04330834d129e33dc50b85490bca1a7c3e887cf0f420f9c5e8935106e241f45be9481030a175ca5e818327b633ec31d95ba87cf0ca41b59592869b19f4140866119ea14c48c2837107520d345bb838526ba446c3ed83290d722eaa1a6ccf5230a0eac1d48281030212ac135860705520ab41a685cf252a4a6404280830102189c28885b321de161429284e8869b0a041358607055a46141b8867306b614c40c084ab0d3a1984293936f069a532495f85cd0bc6021426883e72a7a0ca4a498a58a30b0a0433e91852b9651f43545185830a52040c0826b259a0afc303929305520ab40c1864b257e020c03c8081230a51ecafe4cf58cfa0a0433085f3087a33d41ad837107564dbc5bb935d0fb656a635c86a2a6df1a74135860725260aa4ae485570aa608b403e95c499eb10f42f9867d050233d4ab28bcd96ee4d743ed86b914224d3c98a8bcc96ef26045bb8b2526de1524194836b2b9d559634e92cd0caa572267ac281030217cc33e935119ea1474a23935d28fb1f6c35c8a1128bb4c549ca8b10a88f26045598a4906da0e1c89b4cf5850252049ed863b20fa175c9a8867d288e4fa4ae5947f0d5208c43ed86b926de0e148678219262a33d29b7d31516ed4d761c2939ea5e3572c3545257a8fa559425586610fba1f6c3c386b917560ca4a2292570b2613d42b684ef0416021ca3d4baba5762eaa6ebc68b2b75313e27c86612b5d312616783fb236d30ce255936e982b0cec095434986f60b2c1a486ac8d771aec58b494dab52163a474c14103ca5732473c02d030d0cae04180c7259d0a0697888e705020cac60492fb18310cae14086610cfa0dec675832b09420b2c2e1c7cf0f921edc91185c3230523262e29186918f556418a935c8503231c33082811806306446487c923024aa45f748c9a5f22732140c8c709e20dec66c837b06ee2df415f866105020cae97c8a16850313e424f837b12a225341bb82cb0cfa19843e887cf0e321dcc3c387b72ab21f042a485c50b6e375c18a832d06560ca42c98cf7099a2f442f8840b0ce22c5c963856d06c603840fe8280918f198461988c7119230641bf8381166629a44748c15139a517497c4c3386f6198450b836525f21f248da918704c62c5a474c2bf2a95239e62c88e7189223a4570939513b923a63e49181255230ca473cc59189e4bc45ee838714f20e145a088e711d20afcaa58c550bf22f7433e86612bd62b842f6946aaa97181c29984ab0aa657b41fd95f50a62149c2ef844302f6552c15455f58c0e1a6c27180a104d257d2af6c68b0a6612ac27984e90b16050417e55eb93ba0db45704e198c0e3862978c9ed2c1d4b8e1b295ed25f127b633089ed139a306497c86770f92460435585ff17dd27b6330867d059627b450b836525c64be24f6c2cb232e4bc42da85ff0d3e27b43e483652bd54bc635596110fb616ec9785611a3660d944c9560f97ba19f44ee8c592c1e1f248c086ab0bfe30cab07d39515c15836153824f259d582e97887beac1309843d55607a7ca43b4239560582d20522b01c0db23d938661d382a899af13c42a58e1909f2335ab00c69f26d31f3c3e487b724464da28cbc26306c64e4c91f83408bdf10c42f74349a32e0d22affc7b50f6e1f6c3e793d4abfb4a7caaa84ef05fa162aafdcfa1235e47faafcc6e1031d566e3c387710cc2130cacd8690ab5f1b243b787bd2b5d57de1e79164898313e424f86610ee21e1cafb84c0a7c70dfc300826527c557deacd87c0abeb05ec01955f38dc2061a3b5c76b0e61)))) (q (q (q (ReplayFast.packedGroup 6 0x1aec3308349059602cc27e835d0b860d9497c87c9236a0d1c1318ac88b8702cc35d85c30cc20d2416591850a620d9497c87d10f921d948da86c9129a28ec54592371509253629981ff02fe05eca6285cf068e16ec1318aef15ea25343cb8b1aa30b02cc27e86bb0b8619841a4867d059617cc1b292f90f9e1f243e98787236a1af48f986c90ede164c8ce918502fe05ec33883472ae2098c4368468a33b1dbc52882bf0c0e465e5e38626a30b0d1c1a1826306ea2c6c4368869156e165415f954b16391e5e1e785628d771aec1a482cb12fe0de48cb899a8d77170c33083490cfa02cc27e86bb0f2e335c4df51338b5215ba3cbc533103605fc0bd87970a62531450947978be2206c33895710cc211a42c991f30f7e1ae49b2899a8d7702cc2e183490cfa206c40c8a1d262a1f3c3e48787236a47cc3cb85951352288415f86ba99eb02149944563890e158a4a6c86d1299170e1a485c3141e198497c87c9236a0d945878ce584c6461a394c411258d1b26165837906850d76330867d06520d7439486948b8719841a4867d0596128450885c3143a17c40598cf50ce233943644cf589fa198433e89bf06521a543df920b19e9375e1bb8b2699eb44e44f945c38942170c97c4793a62a1e4ca5e4ce58b6e5802364c4fd09421984a9686c899af19f4194835f278a1a523b7c2cb24fd1b2636487bf0ede56b48f94ca584ca0d02641c3bf07c131262428626986702dc94645ef8bfe17ba519c5331465302630295be97df18142d4856b08b6189a1a4c65d06f619f41a485bb26e12f4697f8540979b1efc3de86b923024f525e3c4850a812eae24b808c9723025401945e78a92179c30082650b912dde33194449627416c0cb8eca8abf197c2f3855e8e0707ac38182048fc74ec439f87e323611aee1c8954a86bb1984165835c86a30b2c1bd931f0d420d4435d458d8d1618242c642ed81060bb2579c6050b1d0fe62d6868b0c0a0fe42c549ed8bea481c4f68032946712ac34d868b07ce312427448e9810223a24f6c3db08d904be0598c190cee04bc1ba89ed071a2ccc30086ab0fb61ae44e6939515a527b60598bdd025e0dd44f64a138be2253633895608d774c7c97645bd894216f21a8c7c90b8246d48fa40b386a204bc35d80b30a5a285c1c68399073e284c166894d19ee19c49988305162e53b4357836d1ff2431c18c9114929b0d440598ceb262a1f24911913919491306292923c81670d4409786bb142e0e345be80b30d3619f41cc839f142617c433882cd26620c1408b86af162e4e541b687d10f9e1e84260959b19b20f9c67d821925061a3c85d47b38cc2253235dc351025e0dd43308c59142e0d949a0873f0faa4be2059c7b306a228cc2f986bb06e2061450b85f3162e02cc2989235190d1ece1a88a3319ee0d440978549071a2df498a87d10f4252f467d8605162e2df41308553194a180c2f787b3190d28ce1a8812f06ea198462c8a1716ee33da1f3c55318650f66304944e86a304bc5d5838d06a219841f383d88f57181434585a90b150f9e33e812f06ea1f248c095cb0d550f6695d936515d50d461f3812f17560e3433e866106a22db49ae87db0d724d945854351972204bc5d5838f0cfa2f1c9ae87dd0fb61dcc35c83510cc24d941ec8a3286a319f49ae87db0d7204bc33083510cfa4d743ed86b9025e0e3c330869f26ca16ec5198af30f562c4a1a8c69d0aa61814271835118664d94af4867116212f1e0978bab071a19f41ba86612bc22aca5d5c67d025e0dd433089ed06ea5784570435d865204741ae82e896ef0b2c5bb4b91825e0dd433e86ad16f31f6c35c931496ef0d942f292e4952f1a9c1a0494f86c6576a2ded5ff0b6e16f4a20869e8b231cac1734281aaaa1642097c12f183219dc140930d18110a0633b812f050219844a78b91139a0dac35187c92302579c5f74a598cc255da4a7d35116662b4c4e686010bda0db40c092ed071229a2369d22323050f669af8b028637125c1ec846c825f04bc25085130cfa0a0433086d3129e14b450b8a1306e22c5ca40836d272a44d470487cf0f6e0c3c18d9115218e0ce41144a118a924d1c98a494f8da60a049a88a12929b0ca4163836b2735220e1358607057e4a4c2f992cd248a5592369c12f07cf19f49864357823a216c96f434d82e607a218ed31104ff02f4797412f850219841a6812f19d614b4504827f11062f1a13fd35106e22db45858385246104be140827f063a284c1ab83a9075604bc1f34477862a44aa1f3c67d0cc2253c978412f8be2154434e826b0c0e4a4c15695c916ee110429883e7005a04bc0c092bf0a7a0534aeb9015062a45621f3c181257e01e49044357850209fc18e83572902284c23b83e70502060452c43e78be21814369863b2a720f9a369c5a90c0a17c4a3f8b7924f111de1408357030a520433e86610302060c50885f10c0a16a423b863b2a7255c4ac5858f00aa00ca23bd5970b1a1abc114856f00fa46721abd4810be2154434e82bf2b924b345bb84410c8654d218ec4f105024d441b88181063a336450b8b7d162e2a8c27c836d070644ca18ec28126a20dc4338818328861abc0c0921120fa175c0c285510cfa19841ab853107ce1a3423b8565070a4d7424e8cd71ffe433c18e87da87cf17c42d4894c86af17c433895710da616a42c7805508d1) (ReplayFast.packedGroup 6 0x14c42be47438fbe4df239acecf21351a9e1b2837b0d4d1c6e1bd8c168e1b485c60245c9870229ba2cec18113a22f841b2834704c62b5a2bec3cf22cd15ce9a88c4489774c54009447da4ea2bd2226c15923c1004e3388013183a004c338844d18ba0b2c32d8d010d060dec9718a1a889b19c4009844d1a0109fe965827e889b004c33893511702331490b87db0d72286c9ca8b18851b1a0c98641b18d060d42009c0130ce22ff40d88b610cb6331c90b87db0d724d9457e41d98c0e138a0d8c0130ce22ff43388013198e0d249a88c4080270764338865b051a4d9455a81b1025e0a34a1a85b50bc6004c302867709fa196c35492ff0a821f74242878723e6164c972436f848e13f42a0841508710a3632d81b10cee04bc27e87cf0f0e1a548f982470ee2144c3e986bd0f92460400986710ae648dc354854102be17fc07384150b461df4489806c83b306c409786010cee076435587db0d7250d42f185bb26f6196c9b287e10d7a1f743b887df0e3a13f45e6869523e6091c2c9801305b218ec1b780b31f5249e424282150a8e0a340af80e526650dbe32d8513048e164c16c863b1f5249e424282150a8e0a34148815f01ca0aec023872123da1c34208836f032a130a0ecc1b10c0204bc27e8677002615cc16c865b070a48dc35492ff0fba15043c391f30d2a091c20a815f0b460ccc3be873483af11c429841b18ce2196c0eb8375089a04bc27e9351071e2e0c5538a1d03aa150c3c486f50e362a9c09784fd183e19f42a1878d0f16329c3c386b90c0602f434a9435036216ec9da41d783b2004c338863b0976317c98285d7163611f40eb8cee897719c419f844c83b319c422686710cb62c6c9b287c9244619c40c081d919dd11f650e93950f92488c0ecd139194d075e58d930504e20dc4a408aa726a22e0c4ad8183183e2874add838306da516466e4013934a19c400984bb00262694338865b025e13f40eb844d0bfa19e43388bdf06fe1aac3ed86b919ae273a0ebc5fd0cf202cc10c844d11d623bc3d38385242e2f342ce859b242a1f7c34a85bb0bda1c7423e4013934a19c432d801303ae19dc30081d919da24f449f8c0b070a485c10c87df0fba1f6c38e87a10f0e1ae4941859d0b3604bc27e943526ca1a542dd847d865a0a44b01828c83b306040eb86710afa04bc27e8371030226940eb86010cee19c416c865b03b20dd43558bcd242a1f7c3ee87e123e61a542dd85ed0e3a1dc435e859d0b3611f410c832d05220a3402380db23da144e01b803b098511f646788cb0871076614186710cb6520411881d914d62b541c4926a83b30e1410c90cf0a3a43420ebc0130ce233bc0c08671134a28745538c1f070633fc23e8b1a80270cfc33882d90cb64bec2898aa7094204bc27e877f24821eec96181d703b21e2c00992b28a2719c497d8cff0a260dc44d28283071e520450e8b1b04620db460f82190a5a431a2becaa5143204bc0ea923688fb08642fe86790a9617b413093950fa21c743d085c9052215f423e8ca6897733fc62d86770c020dfc35587db0d72335c50c44398a8615040af80e72a3d004e21c87bb09424dec9b2924906de1e0c3a187710dba1d3425f84bb023e1034009443989421f3c3e48771244612ec94d9183081a124421c876896874b5c96e49a5934a04ba59ac5f319c126963388c1b16fe2e0c3388b3501662d0c33c930d16de48dc0c089a503aa292a60dd29518351e9e33c92d90f4d4a5632d84fd0cf219c494a85f90d524bfc2a087dd0fb612143c386b923e61a7c2c985e325df181c972c2bf0c4d4a569a8844c983719c460d80b3250f4d44479527faa1a14c292bd36b1f4148e61c38be0889b307c0598c5e84eb09d422652378cce13f433b930698c7026c95e4c618136061a62ac65d2601310e9638243048a1a4a61ac4292ab923ce62a88f198c2318c61a923711e623c433b865d0d521f743ed87e10f0e1ae435e8c4309fa51d48f986950a824c54073824702be1224977523798c617fc61a5235805200b40c74293849607d41498228a4631ba43889414a413024405f51d789f64b9a2c8d19b06d208042c887cea33b129c94d5197a9c646569399314a30b040ca7d4703846a1c0a18dc43b063517a62f493809c731954aee4ce18d3a572266bc66725f1313e20895a29813064cab344e38d36138a19ac24706692fbe2f88c0887cf1a6c1f3466b8cd64e42584c67f2bc52bd6335919483e707cca0f42db8cc60b6a4a7c15929f51a9e35393408d93573407781d08d774a1c83f45c386f229422b5c37906ee29421aec5ed129d02ce2e18661069219f41ae849f140e4be41b287d10f9e1f243e987650f0e46d435e876f16d60afc30380b309fa47cc2c9856b18fe32742dbd237161115ae2f9919686bb19841a4867d05960d744648a1119ae16dc3e787c90ee21e1c3db91b509761a442e283c90b261b242f8856b0ce21aec4df46c98d7628722dbd2bb25f227aa1aec661069219f416585f311920d7466b86c90cc228444df8a1d0ce2313c2a585b7144250d42d487cf2b6615aa4a6c5530c0a189c343c09725550d7646485f30b8619841a4867d0596281c1ae8bc509e2284497c836519ba1f3c33887b70d0e38e47028ce107562fba464c4fd025d1b2697c83650f9e1f243db91b511911336026804909991aee1b283468b87)) (q (ReplayFast.packedGroup 6 0x11f4369867d0be6074c1fd80130bca16842ca859f0b260cb42a4865b0c7e18f431d8643128e32f44a28cf1119202cc3029279286a314410a87d10f9e1f541b893510e3a1dc43c38b750d5e1a54192815f0606045c65084bf0986180c31b84a3094a156c58787c504c210bc21b81ed0bc21acc14986b7076e03641ba82908c87004c1968643262a1f2491193531925190e23e867d002617942ca8593065a196c321863b1192128405994350f9e1f243b88787244612fc34a9139022e0c946558c3924f20dc43d746d387f60cb4608857d802617941968c01286a1f24911913917ed0fee2be801308fa165419683fb199633ec51081d50da62aa22bec47d00260cb42ca83fb199617942be8cfa8da7060447980b318450fee2c9863b07f60a722bec8c9263650d21fdc5930afa18ec2c99279087a18f42f991d903ea01541968013090a1b4c1fd8769198624bc8db8a9513fe1f2c92346d3890a004c2f2832d08fa1b4c6618cb709f64ab498a47698026179423e86d3825e2324a37442d836a10b218ec32d18ee11f418e8c2d01662fa218ec32d13d60c743698a8518ee1da423e8aef06da04bc29881d50746567a369c38f063b0cb4635832d18ee004c18e8c81086a4c5436987c8863b0cb4577876903021dac4f5836d26a24c141b8831d16991f2e3e593148ed30cb463b8769065a004c64093150f92488c89c8c6a8ed7060454245e78bce2d323b4c32d03022a142f393511699179e1c18be88b3b0e1c595457386922fb2264c7d10f9e1e843c395e506264b4225dd181242d124661f834917f50cb623e867700260cb42ff8b790d510cb623e867700260cb4248865b0bca4dc41c28349231a15cc25d8c2f26a2480c5ae44bb830230ba248c013262a1f248c0847d0cee1aa4300832d0ed20cb4264436f8b4208fca71432d88fa004c2f2836f088a19dc16c865b065a12ec35485ff025e2324a1a92370f9e4bfc2a0878701ce1a54348815f0b3e1684199876b09210cb623e83490cee4c3432d80130bca0dbc2228573025e2324a1a92370f9e1f2497f85410ee21e1c8c080e70a2647cc34a86a90b3e168419685ff24a6243c0c088e08afb17cc31f863b0c0a49e427182930c4d14a689c91af2bcd0dbe23e867700260dbc98a87c923021aa42ff8601169e4d44264c47d0cee1aa42ff8c2f06922faa1b7c57308fa19dc009867105b2196c31d812f1192179446585e7246e1f443e787c926e24bfc3cc87710ee61e1c8c085410a2647cc34a86a901ce167c2d0815f0bfe15f4278836f0302132424f84cd289a494a264c6770d5217fc618890b0b390dbe33b812f11961f248c086a90bee1f3c3c391f30b261dcc98688c90a520dbc264858b18f24fa4afb436f8cee47cc9868cd11282127c463836e8afb11f433b812f0026232c3e491810d5218042ff85f7246e196c46487cf0f0e1a540af92ff0a82039c2f3930d0ae615f44128c0d16e246c4943482588fa0604478878386922fca2bec47d002604bc3c391f30b42167c2c9865b11921dc428986710c76162c9f487830a6615f447e92528f0714a44878c6916a64b1c1e782bf21f916761a4836e8ae711f42b9812f0b39179e5bc923a8b6b0e241c28974886310c42f3459d802611f433b859d0b6a0d941a489c68b3b16742b98c3e8d4f0db41b189d88b6b47bc3e491812a361ab22cec47d0cee004c3c193150f92460435486010d4d15ce2b9859d0b6a1e0e23e86770026196c2f2937107120e1c3b4d351165d16d62ce857308fa19dc009865b0bca48dc9b881d507124d444c0459d8ae6167425d937e8b3b15cc0098b7908fa19dc35695e707022f622b9c4bb0b3a11f433b86a90b6a298c2b994348b3b167423e867709761aa490b85ff0b911a9e9a88a448b93290c9a88a728b3b17243ed86b9002617942ce45c988fa19dc1a486a90b6a15cc2ced435287e25e22b9c47d05b2196c3e986bd0f9e1e1c33b8a63104a209c27e91f306de1a5223ec0130f0611f498a87c9230246d42b983650b92167400987830ae64c543e49223240646048d88c0e8b3b196c2b980130bca11f43c186a7262a1f248da918117ea17fc35486350b3915ce3c18013262a1f248c088eb11de15cc3b49351119d15ce3c18013262a1f248c0857316c6485c5ff4769a6a21e0c00993150f924604911818126ee1da2477c78300264c543e4918117c21a0c35485ff186d23ae3c18013262a1f248c0937f17c21e0c00993150f9246049bf937d26a22ce223ec0130f0611f42f2865b11d6524c4e848eb91d625f22e4d1b10b92464a475c783002611f48f787c9244623ac4ef918123622742475c18124062832467ca4f242e29ba23ec47d13be0d8c4cc447d93fa1e0c00985e5286a1f248c0935108fa26023c1c783163d232e2f294348f07333400985e50f0650d23ddc4f727591e0e3e491b524461e0c61287bb19e60604632836319c91eee666913919591e0e55587830f921bd43dd9351170e30945118cad070646e23ddcaab0026179432d8c6506c6098c9218c248f0733f432d8b15182e1a0c3c1935118ae0d461b183508f0712ec3c147a786ca28523c6d0f31e660a1c863478396f6485c60b477f96720dec5a242758eca10c413a85ee89771f6c35c84ba8ed3303c90b8b7288fb485c4e84449885e173c2f283cf08fa11242c98c488afb) (ReplayFast.packedGroup 6 0x29aa249c49317032dbc5bfc99b06ca2b9a5b7c36306da2782249cdad1b1a381c7018da91b7a37fc0b080e7009608d403684930ec211ec24a8d3b27da2dba5bdc42b16eb096421c4aa18aa2154c5508b1a96e7361c13b8d8c96e349bc1b4836317492d8e2a8855304b62d8a5b7cd191bf6111c7014b63884a16ca5b0cd0d1b0e09e46c14b538aae155403c95b88457093c1154b4f885610e257acaf51bb92cbe042808308712c566ec8db104f23492587cdcb1b4a09e468a4b019b56378c1718d5495eb18fc32a83051be636d470a82df04ee2b22577c24301ca0aea55ac45f07c12a961b4927c95432c7c2ca8b1c950b36446c14a6ba9ca3632521c2e31b5d28667138e21088e347a224c5530aaa112250ac5510aae5002508cdb10ab6388a4d2c10d2a11267e17082e3213925064a0827e92b7567440c494b885210e208eca2317ae0474666494997ae2f4c2ca8bd4928f288c50e85951441251606f81590326077a4a0c12f198524fe21385108f3f48ec3cf8b08927b406c81b82791d21244e097827e921f1e4491d47f186d20db43f8490b91921a5242dc85b0d4123f60f3959091e3129c98b48efa2ee3d2c23d917091d712ac4cf48cf80ee01cc28747c38cf21f0a465c5ff2895231e0d2906d08f641ca441c47b1dfd209e0209550904b3a2c73c93fd1d1d1f66028805509e506be1c481ae8faf0c6410f40c180aa03023e5c0ed05da0eda3d7c7af070e0e1452747af96720e2453747a79d9a06647d34797a26a3b2c0cc8fa48ed7090ca5d43618486499a1a2c36106891da691192028eb30c34275471b86c6098c1bf86010c851b4e2f6836d0d411a160c98eba8ce319a495344018836100227cc68509f119ae007869b0bb2110cad2465b8f921a9221cc5530aa216ca13fc27f0bda2c5213fc27f18ae1e9c21c44bb89761f2231ed2dd24e619aa21cccfd04fe315c38d8cfd04fe315c21c85c1182e47d439f87d50d4910e667e863d0f92460421c86aa8c871f5c321862f27c1190e35586290fad18f650a827f287e315a31bc363276117ee34194528b4318bc350457d8e321f443524519801e1abc114824d060911f612a820c84ff09fc1a5847d19d206041c6851916f62a8465192cb017a3cd428e8f328a332c541b68a14899b4c2c8cd427f982e11f46748a15099a2c541b6827f190a51e405385190a3a3b3213fca15162a0db467e857d129211f46748181099a220c5bd8aa104fe328a2bec47d19d210f458a89491296060c0c2920103022a841a785f309c633843028ca316f6582467c443b88762cd223ec47d19f9146650a84cd162a3214a3c95a68a2708046d5447d899a144c3ed920b08f9144e90d8c168a1b460491184a7270e47fa27cc5fb23ed13362668bcf26a22dec60b838519f913362668aa119fa0e1c60b44cd899a060467444cd962a466c3e4922308f9132e2f592de88fb146421a8ca288731a0c60b43d18d3656321ded45b0d410dbe4648cfd09ee338a196c09b03a1016e0078041007e0c2200bc6dd002e016c08f42938a5a45ea0f6c49f0cf613e42f288cb14221f443e787d30f321dc43b987870d7a07b428984cd09961f04aac85a1062210e2133c23d056a1c8c38386c5000e080a0f6c3cd0b3e15720d0c365152d004e91f91ee801f0a4c1968c0100260cb414985e503da196c23e850d13fe15f48f787d10f321574a7187c9236a1f3c3c3854905b219f4349869106de103c0078b6526a2311c16587b7077a0f443ab870b04ce461a007c47d00260cb414981ed13fe15f48f787cf0f0e196c33e8693064a1f443cc94e303fa1f248da87a10e3a0a0c3b794bd188e332c1b88303022e2c0413081a10302003c54a82b307060a3c64941a184c2004c196829313fe15f48f787d10bca152465e95991925003e19682930a1a31dc00981ed0cb611f44ff857d23de1f443cc83710c7e538c3028b010fa61bc43e78787125e18ec0c0818509c62a54661826f0abe07542528cb70342555413c800e8afb0db4580456383fa465a286c32d0526330c28684871925157e33d87d88a1b004c32d832d0526330c95d87d10eca179428691ad192514360f684450a1a14c42af86210c4a45e22afd1030c3e4432286c47d03da004c32d832d05264aec3e887990abe09e458044a58c0a51fa224c41f07fd0a4e0f68293002510ce0f88272863b17948ca855c8527179423e812f286a1f443cc94e30cb623243e787870d321dc43488633097e056c33e855d079a08fc28987d30d7a0cb416c83330e622fdc46d89d32452122c0ee854683db004c14981ed08660c72149c1ed0026179423e8595065a0a4c6448ccb19f650d43e887650f2e32aa1fdc0b317ed0a4e31d859303da0c7493c80130bca0cb423e86710526330c9a187d10eca324c24385630ab60fec30c91d50a62429a1fdc1ed063a0cb4338863b0c0a164c2c593e924f2004c29889ff1602475405383fb1da2156c74c43fb8c7e18f4ad5429383da0c7423e80130bca04bca1a87cf0cb61e1c1e787710a1a1d641ad87d10eca1e5c46486710c7618142c9858b27d20cb432083ab089214c48b284f109aa149c65041ed8026179423e85950b260cb4338863b07f607b42f98293197a33c430292790b164fa409788c9286a1f4c35e8547090a189c1da91d50a5a4192251c5df08d90a4e321857c83db))) (q (q (ReplayFast.packedGroup 6 0xc1450a82a88af337cc1898dc88ac736946da83130b3e3682107c20f075606845f18ad9142a0d8c2a88c1f0926195431f83051549083e2b185531846235c46d8551183e124c2ab8665184a165433c8df31bba15e410a8231074e0a0c107835b075a47bc6cf87d10f9e057c07287a10f0e310c2bd84090d2115e62b18ddd00260dd42e985db055237241428b3a8ac7164c2b18551183e19942e9801306ea176c2cf82a91676154c61185fd0b260d6c1d691ef0fa21f3c3d087870c3e306461286790d2215e41428dd50a7e361a2b1c563041d004e2a88013183e19942a98c23184a165433c89670c3e30642b1820f06b60e641d691ef1b1e385c3e7853f28bd083e2a88c1f0926195431f820e954b49f45ca45638aa2158c60f49678aa6004c6118551183e165470f83990ac6259a107c30515b22a945ca4013841e0eac0094b1d8aa6155c125822c952f29ac0298a96928f251c6c44a978ba6176c1c9925114d525669f68b0e804f016c45840138bb6174c4ac820f152e009c4ac820f0026124c6178c5b1bc6374c4b18dab23fa00e41d68d8f02be039458e935118912c762a8855317aa2f4c4598b1c98b7083c4ac8c2f071a31262ed85d312b24a4c10784930caa18fc1b98c41981a0c22617c5d30bb6154c1d383990551305e1948c64804f176c2e989592526124c2a9802707220aa415683a71603303458040278bb6174c4ac9293041e009c54b8c0d807e155c2aa809b020e00ca013c959041e009c57a4b6f81024afa57ac5d30bb62a5e1cc82ac804f176c2e989592526083c2498027152e0104a844a9796020d2c630402785b2174c2ed85530aae009c0668083045a0aa41a5837292c7174c2ed82a90b3e387a4acc963041e004c2a88959164e1b741cc8daa92b3004c55b855117061794332820f06b625624b1c013156e15445c185e50cca083c1ad8557042225661b88b470f3b0b2c1318a968dbb2e0c1008ab68b3f154c2ab824f0459083e009879d12c637dc2498de10caa083c2cf8329259a2e1a2cfc4930b3e19549668b268b3f19546f0859f0aa618fc02d8305060e29ac1d38958841f124c32a863f16de35c41078307056b07149ac420f841e2c9c1c883a11b9e0ad406d80e11a764f9468c42b5892637841078b2716de35c41d08dcf04860e4452e855117a617943328ba50dba1c8caed82b48dbb124c6f08b270742373c121839126b2354c0ad88b3115e154439786dd181a1b1419b8e15080602cc21c8123010e040457a4c0d915e2f4c2cb86c496df083c2498de10caa15442a985570c7e012418c81551b7a08b411882a3237a0e9c119824f1a76373c1828e1501b622bc5e98b1d8b2e4b1a107c4930aa6155c16c820f1b7a08b41d380870262541a107c4931bc20b642a88557063235c458e8af5010e059410794e8963b0b642498de10aa2154c2ab8555020a53a4a58820f1c2a022c2ba83ff1bfd2bd60e281448b3f0144029859e92df0dac1af89e092d719545b892cd156e26041b38b2692cf124c70f83a115e9258e009895d92ba0d944b1836d156d258e32a92cd16de2b9a4aec65512ba278496689a892bb0d8c4cd4947a95636123cec55300262e1424986550c7e1e746f08df70722251c1838e3912b34d642cf49478aa62c742a88cff0aae084493e8bd48f3b154c32a92cd188223ca132c2011b49004e2a98557050608c400982191b7e0e841d183991b0a36f46db82651a2209ec0cb899a84cb36f42498db90caa15442ab863f04ca1e741838211159209dc6d0479da932144e038954884cb0b64a6394e68027004c2a988f304ca0e8c1cc838f1552144c510459f9ae20c646de45138aa62c741b68d8d03aa33ea132c5530aa233fc2ed8557260a2f5458e82110a2506862ed865507420eac1ac40138026068413282cb250652fc3ce40138596154c2a88cff0b3e004c652459f8aa631020d0c5530aae0a0c11884930aa206846dc8dbf048e0e841d183991b6e36146de80e502be167c4ac896b1a0225bc2cb894692b316542cd895912ba251a2cfc5510aa6258c4b38cff1a06167c4a3c36323d9068613282cb050615442a98219181a33fc32f85e50342251a249cbdf073e30bc624849306ee305c6df44938926174c1d885db17be0e7c15485510aa6315e5c28b8318a316545c34c49892619541d485db073e0d642a8855318be23cc623c59518c9305e61786550752176c1cf83590ba60ec45ef82a90aa6305c60d8df7073e154c2e983b10bb62f7c154865507520d6460b8c2f04322d8c620c363163930be24985510aa6307c61185951849306e1bb8b62982f124c2e983b10bb62f7c1cf82a90aa2154c5c28b830b2a30325b1c8f304322d1a249c3a90bb60e7c2e983b117be0aa41d984930aa6372470a8ddd1b3e387c4b482851676222c18f8d81021a480404a8b631351303e5b7899a981b340c6128219170d302e38b8d8097e72fcc7134beb97d6364a5ffcbff082e10547184bffa79e39025fec5510aaa52b25f9ce370aea370a5f5cd850aea367a5efc5530aae522a5e7c5530aaa0ffa5bfcd1d1a4612e4684496991ba25a410c888e96c7065c6954a85950a367a535c17902fa48024a5cdd71749124e2a9855704b608b42ed86550aa216cc4a58b630806107c21583a907660e7c1ac849312822dfc53544938aa2155c23e849316de) (ReplayFast.packedGroup 6 0x2a960af8dea92c7039ca82495d9982165465f488d9c82542c71741e18b3e2574446896301da07824edc9c90692276a446c8b512ba22342cf8d4317fa0c9a45ac8b50b3d2a8618f829b1b1d29ee12d91da8fff1ffc40b83490ff1295604893f8903f207c6944a1d8ba6173431349e58aa215541f28e33088a119c05c8d2092d705448c249699c76131c6bc49678aa215541f243278ba617341934963811252ba4afc5510aaa108455a488d911a2574722859f0aa62ff4186895f1c6a11ec716495f8b3e4f642a9830d0ca6191c274895f2936258a18ec6650639258e2a98c990aa2325c64d865f0b2a0c724afc1672ab525764468d9c8ac70144086856292b31084a5748d782ea07a2446c59f11ae22324a4c419179d235e0dc9221295d22d62a885552b0522369cc8d989113167c3b1c1070ec5207e0b681b925611d8ea57808902551c4e1168dc48dbb06cc0f446ab8c8e194c028805509dd19e614493f88b3f38942cf851d1c4517f62a8855313c9167e2968e228b2f1c4c398457b809e3032200c5530aaa10022bcc42729ed141628088c90a0915ae2e985db0aa6155ca5a9339036e06d415682308ac7155c2aa803d1721124e1258299241d0a6e14d9530872f0724965432383860342133c1bf0295099601a951e84bb0ac458e82ac841f03640728d34804f15448ea80530ba6176c2a985570d0608b45ef8b1d00fa009c107825d071a378c1568dab12c6374c9f689a50072346c6b9827901c205545618ac50b2e099a12ec5510aa623cc5d085f90d561f6c35c91ee841f154c2ab822d010e2c745ef855123aa014c132820f05460e4412e83991b5109762a988f30bf20b1c341855104ba04c4a838397293a124c0d2876324c60c8a249cd3705c634b2107c5d30bb6083a132c5d30bb60e34107cb010559009e2a98557045a08cc03e8b1d0b3e2f7c2a891d500a6174c2ed8375070e0ab40138da51b9637cc01c820f152e4fb42fe89a5181a345451a881f146e35b46a780e10b2e52a212eca2b040229ea107c55311e62f7c2cf8df30aa2083c571859515c9083e58e837517be15448ea85fc804f174c2ed8b1d06ea0ab41c385530aae08b403e855123aa014c18a8027152e4fb44d28c0d1ace35ac6858d4704f20b8c5134027870e009c52a832914f9009e2e985db163a0dd41568bdf0af1004e2a98557004e158c2bd8013041e15ac116859f00fa2a5c132420f8ac60a0c12e835b12d5004e2b18027041e004c1ba84930ba6176c10a831f06260ac40e18d6c8af7158c12e820f00260dd424985d30bb60cfc5b8857b042a0c4c15483ab1bc115ee013825d067e124c009820f16e215ac58e85d30ac6176c1ba82ad0af30dcc1ba83b71bc206ec18a8d708ad7158c00983750ba6176c2b582a88ac7155c12e85510422083c0098553046215e46d08563067e0ddc36e894a8af3155c12e85510422083c0098493062636942bc855312d2009c1078013183608644b28a6a8ac7154c2ab823104ba15441088027041e004c2498db91b420c546b480510ac61c5c5358d4d05c622c22b1c94b0ac60804573456b875636f22b1cc5f06ee2e0a132c01306ea09742bd820f092615442a98ba511e6317c6238678804f1544009820f004e158c12e83750926099452e8a7f0ad615ec444426580260974013820f06f22e9460b82648ac7317c1bc8aa6804f0974107801306ea124c2e985db0caa15442ab8359042222341c18563004e257c5c18bd3143a0eac1d68cf7055a0754606949c8ac7155c12e85510422083c00983750926164c46b85630af31b7459340278026083c44683830bb619541ba825d0926174c2a8855312b20c544ae8027116a2c9c4a485791b022c744d282ac92bb083c0098313062a22341c185db0caa0dd42ab825d0aa20d64108832912da25c45c38b1f0402359c6d089a5163a2bd24acc55704ba154410884930aa636946f9894904022a8246bc5d30bb6167c997488d8aae09742a88211041e124c52e8aa7111328ec1008da506522aaa2bdc5d30bb6154c1d393dd055109762a985570af608c4249820f00260dd42ed8551260a097446b8315062635a450a8db712b22e144448b83111a259c2bd85530aae08c42ed801306ea4c1410788d706260c546b4825d142a25644ae8dbc92cf090c32a863f05fe0eb46a692771b0a056c2cb92c892b336dc107801306ee0e0c1448a7f1a66073c6e348d78af615442a985db00260dd4982820f0aae08c42498db918362e0c5c288d718a215e246bc55704ba154423e425d8aa615ec2ab82310926235c6dc89690caa016c31f83090026083c18f8d6d020a480404783050bb60dd49828b6306f2306c55b825d0b26158c11a83ab1b962c3c9fc93ed1a6d235e2498013041e18fc32a83090aa6155c2bd8231062a0c4ca768d6884bb176c0098375260a15ec12e84930026083c2a98557046215e42a88db91836315a12ec63f0926195418283090aa6155c2bd823100b6083c00985d30b9a0c541898d691b4201440b283ab04ba189c46b8d1124b203dc5d548d78926004c10785791b6e09e4550457b80260dd424985d30bb619542a9863f0af64a4c15482ad074e31022bdc01306ea124c1d5857a8cf337cca53831518150996573855118be124c2ab821104ca2e922fec5d30bb62564156457b8ba6176c32a863f1c72)) (q (ReplayFast.packedGroup 6 0xadc42987230e421c1c36682030152132c3e887a1161221aa02bc04b1fbe011c78082991fca0024a038585202e17cc2f891d527423f54740827910be156c022d005002f10646414009808e3c040258fdf280e35fc6be800901de03c400b829f054a1784a918626802f011c780800901e203bc041804b1fbe501c11785870b0a189a004c0471e02012c7ef94071afe011404f400580ae00240038005000601641728199002e515a04fc0cf005600a404e809f23b256541ff4045808e3c040258fdf280e01140268d7f1afa0a7c14c82a3054a43dc80085e1019a10bca9183c50c4e121420d93bf07fa1624113829b12361f9c23f92130ece13d43c7854112a10a6ea03829b117e1f941bd955502f2238214dc047009a11fc2ff87670fbe1aa4465868311a9087e078841b2a320ffa033c415258d01869d9800f2a810046008806724b211849f680610383376406d8d4280cf019c030c3b500c1019e030801127de53cc69a80dd1ba9018600880c300c2365407487551b0d018600880c30e663662008c0670022038406b8d350186361c06a81b5257d004603380d70186035414d8011163a0ebc6b28d2f15423612008c29b00ce035c061801109260ebc69740118536087c31181c104361004061806100ca018c00a83e5075e365c6c28beb1b260eec26383f5291e1d7c008951c87cb0a6c06183af1ac90a6e10f86230382086c20080c3163a0a6c1da8d890aa6365c6cf8beb0d1e308214dcb1d076a251a10dc6470ca6086c277421f843e019a0e0c0670382087e07180c31b2a03841da8dd48383019c07080d701aa109c10f829b1a6a07840ba86470ca6504427981c103d10a6e1da821f80ce038406186251b0d086e20d94b880cf019c68f80c31a1a078410d420f82da07a2033c20f0186343469480671a0e070410f8d2101d2344c2498d110536342468580150792195431f817302ea285468a8b7f1a1e0c2417194ea8537030c68680d503d1087e694806721da341a033cd29041e342c0618d0d01ba036c6908d13043e0a6c3118d2b1a12195431f808902e605d4a5c8a151a2a0c2469180671a1d0a6e0618d0d01aa509210fc0dd1a42030c68684c5098e508c691421b9a4203a41da8d12841f083c69080e91a26030c1da8d0c841f030c40f8d0c8187037c06c80c327fe341c8768d2883d750643cd41e383d6019403187150e161d2410f951506521692061c755018507862a9855508c904fe10d813681870394073820f158a3754049813f1bb102ae1198245048202aa056c407245100562cf93d90b3e15442aa9583002902ae2a88557041a368a00ac0ab046600542a88557041a02b205cc0ef053502b65ef927a81570054a9380ab160238a405681e10b3e25645fe8e3101ce39042a8855529fa356c01b940d0dfa0f9423381e31a4502b62cf855127d2167ca57859f12b22ff45ff80ab116a348c00a83250a06030c05c844503c238c407385510aae022404593f729fa534436081930d9a02b41068daf04fa0ea4a7240b992ce167a055c59f12b22ff40f080ab03c2125400a859f12b22ff45ff8b01018605842a885550d9e00dc36086cd07ca167c4ac8bfd1602078429f94d30086191c329844508ce34840c980b90a3a34f402789a5039613bc29b46cf83c2125429f80150b3e25645fe94d102de1b3a24ac59f0aa2155424a844507c912562cf895917fa078405589590b3e2ff45ff80151602030c0f08161064a1d8c3b6850300da1d845fe888902de12543674889892a356240ac0ef21d51db6a78859e8ec725642cf8bfd17fe005458080c303c205842a88555006e01b436287610dfa078ca6f859f17fa125469041e383c2064c0f14503806e00e401a895f1a11030e5ef8ac2815703544b193ff012655f200ac59f12b215442aa80ab002a030ca6f8d2a8187167c4ac80ab002a078455a8bfd17fe15442aa83e527d211142338d1f1a46348468a804d0d1e14fc07380c329da342401b92548187347c0268d230c8e194c2778d0b098e24dc06140ab8aa2155c11980ab048e09041068da4815708cc2a985571be608e41168dc8802b140c0f08ab50b3e25645fe8bff01561d8c0f080df006a167c2a893e9002a38ba3b1c1e10b3e064c3b18d62815707842cf80ab0eda064c3b18d4e8edb167c4ac8bfd0156140c0f080df006a2ad45ff8949002a379a055c50303c22ad42cf895917fa2ffc05581e101be00d42cf855127d22ff42a88555295e0f9404484450d9e49540268d7529da355a367d3f71ab102ae28181e101be00d455a859f12b22ff45ff8193129202ac347881524d902ae0558e288a07078455a859f12b22ff45ff855129b62224a6885031bd602ac9f48e288157091c0f0819301be00d42cf804d281a1b3c01a86c10db615442ab8555295e0f9404584450156002c08f820d1485140e0f0859f12b22ff4a6d888929a2064ca6980df006a191c55a8bff0086194c2a9853f1bd21a3c123851d1602389c026940d0d8201b436786db0eda140c27b89e5295e34f403b808b134a52d42778bf319bd140e09c85031aee131457ac1c70a6d25662cf895915e92c3e12d922e960325242cf4af58b3e15442aa85cd116a176423983e492bf343ca4f8d14916b167c45a895f0ba617343aa8626958b039406f8d12958701340258dc092d325a47154ab582c2) (q (ReplayFast.packedGroup 6 0x30d2249c03501c61b0a23fc1370dda0e2a232c65d0cce32ea217c65d0cd21e021fed14d1e6e11ec8a843e5806e00d4732406182e201821abd4ff02790cf61448287219d0ba67938f1b050a3cda13ac0190ca24914912406f858e0ca4037402f805600bc0c7409f81b60384730407982ae05548934043954629a41bd8a788083003c168830a807f130c31684bc804f1cf439f87850faa146c2dc86a4803b0c54a80401980322364013803f06c6007201fc01d06ae009a00ec027003a47bc3e491b50ede01e2013c03f003223da00ec03f004e010c00e88ed00821192013c027003a0104021809f04ea506c42e8363119a1dbc39f87d52a52255213ac027003a003c174885d04ea21244288865067a0d5e1b287ea867b1dbc91f918885d3027c1b18027067a1dbc39f87d50d4219741748954867b17c44664027803a009c020804308ca221204fc01d0082010c2f1941b013d0ba6020804308ca007201fc03f00390a6e72a81931dd501fe782828b203d01f62ef847080f706a40d58fbc803b0a6c00e835b003225b446c886910322ef449785ed058e0ca41ab40798032009c445401d803225b400c829b10d200641b48027111601ec03c801d008201f403f822911b20cf419490912176080410c924f05d2259214dc019116101be336937880b73dfc7548193206100f600791a6803f0b249f1401b8a42063a00cc05b0bd600f4013801907fa227c494887d10aa0da433b860125da0e14461401980b611140138019007e006c14d883e8037016c2228019007e17ac300801b10ba23b41308363085d006e01f83e50cca486400d836d0ff5006e332921923de1f248c09217116d0066037801b0032007c50943fd8cd2227a02dc03d00b621521f2c3e51091016e01e83fd00b510be1bf86428537221443b88710cca0a6a200c3630c850ff6007802710fa240413a89270cca00fc90c88e280b700f41fe802700b6466c3e49181242e21f21fec03d1185016e2f6802700f601e403e807f10de22b430087f1060100f602d803c85d317c41fe405d9c7a0b6a01ec03d00ba234a01ec8d30cee00f402187db0fc21ae435e92dd117617cc98688c5087a10ba02dc0270d06016c443834910ee009c443866700f6010c03e883f007e0cf4437919b06d20ca43e782e9269500fe01f8041001e0dc48d343fd8082010c899405b80b60ff490b87db0d724b743f086bd007a010c2008895115a10f42f9842f88e2244c4648bc68803199c9b283e487fb485c34187db0d72466c43287dd0f0e0a3633383291215016e013805b051a220445292170fb61ae48cd885680b7199c1f285ed00b61a0c333802707fa0d6c1b88877070a57421fec00f0d06199c013803f00823f8c8d382c510ee23941c285bc87cb003c01f804110ca0d241f291a710990f961b8884c878b46d48c0838123250d467b48faf0a7e3eca14dc68306a109d602080430bea15c202dc37b06c61e7202bc04912d5009e02b83c50cba0f941fe802711860d2447193510536227a013c3e500ae0f14013805b116e4e4c3e4918100bb232c45e405b804e0ff41f28057078a19dc13593511122466c10087d10c7a1e6445d85e911a2154c30484e308fd009e1f2807b00f201f403f80270fe2009c9a883e506da0f1402b83490ff5009e02b83c507fa0d248f787c92302009c9a888cb11bd009e1e2865d00ae19dc1fe854923de1f3c217805b0f6e12843e883e508020d242f68283112601741358607071a0afc1548215004e138c44a83cf0c7a09d444c405b878a0c941fe80570cee0f942a484010bda1974162830f00b64bb42ff8898885f0f141fe805723de1f3c3c3867707ca152420085590cba4b4434a9559085e1edc162849300b619cc45488a307ce4c34452449380f601f419e800f07523f8a217c03f008612dc25a8f8b07523e52200d19b06d20ca416395c287fb0f9402b83c50cba19dc03d804300fa10043e78787085e0cf41fe8927119a229c194836905d21a5223fd30d11890ff6020804307fa17c42b742e98e560ca4163945105d212e46f243fd88021f3c3c383c50cba015c33b85930d260ff423f83290b52234223fc42f07fa16a4454442f878a01040219351085e11962f8941a885f249c46680b311d910061f285ed26c60f121fec3e50bda0f1432e92f32476015a1f2c855078a0f949a888430fd64d3c3e7872b0f6621221f2c84d00ae0f141a48848878b21942f688d3078a0db440943c580ae1a0c494866728d617fc48b43af855a47ac15342e786520b1c17342b780924b02158d18f233e232a152c5ff28d50a6e16383290b210166832908080af016402b420382be3e3204fc5e50bda217202ec8c5114a0ca44a1405991b225b4497935111620ca4163807d00f60cf4330803f1032256c7c88059007e00f4735807b00f23e1ca12805c80b30d6c02c405d832e3d7a02cc8690bda216a02bc8d9125e25b405988f6808b2d0c3e0400980a6013c2ef85d50561001e00485f30012501c2f8804500ae403c0258fdf001217c48ea8fd5000e3a042238853120609e42ad8fe50c2e405a02bc04b1fbe00242f891d51faa001c74094070836187430a8c831fca405c80282790ab6217a003c007008e4f9c780400780963f7c02b83a71faa011c78082991fca0a0c00480070006016402e804d0be64e84740827910c6) (ReplayFast.packedGroup 6 0x23060f8820a917b05740b081631ebd22ee04d80a1055922de01b89e68da315a43689416916b119c05a41f38ad207cc1e186588d131a244e948b1849e07ea438d09f22360b8c7d2486f90de21c20fbc1f7045922b64e189eb06f62752455c37713a522a67859025050e40ca453c15b02be3d3a452c37706fe2fa2438c87115cd228e22484ee91430dfca1b489f80a6093c046455d82be157216bd25f0cb20b5c0c7489d8332065c7b4485b81e20724068838d03151a163428e89208e06647b046858d0a065442d4899870a2602448cec31f3a064c827404380860e04448489584fa224e2ad885e8edb1db478a82791cb1224660c837918b1222e4458b210712294a445c385070e28f2438cab1070a2b2a437c86f10e1222601d8039006a3a5a443c88718b230641bb8b7c910f221c5a0838517b9221e1bf837b166522161be8be30712297a441cb4714820e1c59448818b862d1c1c38a408b870dec2e1437d86fe0ddc1be8a7086431a0c190487da0be156c8294879aa8655140c748778ab610449e6487195b20ddc55b486f86fe0dec557486b8fc21af48d548698cd20d7c0d84865a13644441718f9290c314840c446858d0a3e4a42fcb1110be2c344308b1890bf265458d8b1910be28d40ea923715f9218e167820c90c32b5458d868318a9217e56a8b1b06920604571485d848649b2335c4410cd51986330890a90b73d840cb8e6c90af0ca433e869490ab135427843e3a3aa0f8c1d3485383fa0c221f1c5a90eb90f0e21283c307c521464a5837b070a2c8a426c305059e08a2424c0ed21d5139e1af84e68e0f039c34a86910b224c62319d2f7270904fe31486330e0d019e1228066801b08dc91886d7017e002c006813e908f13640df81468b57106c2d548458b060e9a2bec5eb06da15f48c8484383ce079404647f78fee0db4423483f9dae3a842ba8ee48ac300e401d85e50ac1203e04a81868d4300d401b88610bda203c1b6883f0d421f4c378819e907f19744b045618cca158241ec1070396061a41bc23706320b84a174833845e08c4045803107fd006600c89a4905f006454b482d803229aa335c0190cd5030600c80c08e8b00643a2482b803249fa414c0192b750a0600c828090470064519481f803227b2260c0190981206600c91b690270064a6c480180325552234c01908d1160600c85808db3006436c45a78032169a0c6c01903191fee00c91ba8fe30064a5047eb8032484a3f3c019253d1f9600c923c8f97006495047c18032496a3dcc01924891eae00c924c8f3b0064903478f8032471a3c0c019237d00ce00c8032811b0064046477f8d3a1a6c0c546cf8c021b3a3b6c27b04ee39423b1cadd06ca262a3b0c77f070a0dfc5f044c98bca197c98a84c924291cf60a081d08e0f4ae428b46ed8bfe1a04354919f234904de0aa8136899b0dac26646dd81de1f2a0f6c66103d902b602680ac892304bc24846cf8d02495a261c0a109851b060b386dc857b0af447e411f82a2047a002c27d0009042611a81088877155421d467381ae482218dc5f3063519be00793308acb003c2b24305801e0c12185c00f06150c1e00783068cdb003c33940078092001a321c1b5274d159e00785668c7b003c9ed461d8dc21ee230bc1cb2c0d185634d94c08bd300ec96d45bd801e510a2cfc0190856096492d455d8486523208fc103023d02b607380ac8a370db41b489be89cf1ae439c82c9287a16ec1a044bb89764aea1fec66f275d04d63459596804b009448e883d00e6013c03b89711262144446485bd0c2e0ff47a34025826a167c012807709ce17a4417851b10520f84243882d079e458a28dc1350bd220bc2f286650a3610f4273805500a617cc23683c9106e232c3ef87990aba164c2ca8af3106517a628d81350bd210f401280770be64eea2f4c4e70c2a17a430bc055009e014444190088bd317a42cf84e700e601c402781e9100207541fe8f0e8c2b16f427345e98b3e139c24385bc8bc708dc43c45bd809e01442f444e7826a20ac48a8b790b7904d609a84e7105622742de87db0d722424401836b26f516f69bf88c089cf178c09a851b09ce16f429e45e9a01a0ff47a145bd80aa16f43d588a11156199c91d87db0d724d9442245bd80aa16f43d5890524761f6c35c934f1001178e2cf8135009e0144243900d1e860ff4411866925761f248c088cb106d0ff602a83fd118d04d609a85e287fb015402780510bd211ec1fe90088bd301540278051201a0ff60d583a307f9178e0118021030d04d62cf807300e2015402785e3026a23fc41481e91002075430a906d08f63c3a09ac2cd0aa2146c02885eb0bd220ac30b853d121a405409a88c08c2f003c1e888c10cea0e1c9b8865d123118560398071009e01448068f43034a07a483945e98b3e178c039807100aa013c0288487201a3d0c0f494dd06e2231c8398edb227e065c3f445e38a3616f603880210bea02bcada459f922624922c8c16102be1a5228dc53b0a35161e805847b201d156602780510a6f06a40d38f008a37139c027805110563d2c80a81a50356487c83f450380aa013c83a8f1108f641ba273c055009e23ba261c01904de169a184c00f061112f625e88c904fe13dc54c44bd95222a3427d8a92896f05a40a2814b09ce043a25ac4b51db2102476944b5880e104c76a44958032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80e0ac82028037028c00d446f813620f211ac23527e1027604e8c5e82a30544237425d8ba60972534c24314d1249e0ac8926934b039c4d246d184aa1b4200cc04f0031178e02585e280cf03a403348298d1620a2140c68b0501208e007882280f73c8403d8ef9034e3c12650d1fd047a428a644c3890702220a642c1d12a7604340194c839332261c1a4898499035334279449184fe12444a048338b0a20ca63cc4d709be0742635c31506263f72634c2871d39317e14f91ca98bb090c47047618ec231746328377184931763b08b868fff1ffc40d4c5b815e020c10645cb8b961744154412182b2048262bc0e701b23d12628c0e501b23ca2624c15f02a63fba623c27704f63a0a621c6af04620b3c1824c418eaa23f261acf9b1f1e0b7c7b84bdf820e063a4a4cbdf2101250e4a1908281af252406b4b199632558c8274b199122065c0ca89371c99259e4b38b18985f23042f04c2385a600ca604cc0920ad2e860fa822892cf2e847bd82df1ed92526072894892c7259c4b14c1b85c623825ded103177a036c7a1400d81b600325fec23921952ef65fe9102867b090c91542e9867a0ba45de90f8982f069c0d48efa906f040c41b4c0da0e63eb40c98eda98173f240d58f0e98133b240c98fa2978f43cc5e3903697d730245f58e69032e3df2604d02f1d0a06647ae4bffa98a48125fed00d224643547a18bf382aa2e425f5c193032a3a9a03ec5d100f92fa61d4830897c30e9c0fb830897bf3edc0c98ee496f32f7c81b469996f21a6258ecb1d1de12f7e75781931f052f562e685d908d92f4e2e685d908e9218e183886306052f3e839913f032e3b6a5e3c1971d5d09762ed825c977b0a2c85a4bab8db20c1a5d0cb1905ca0b848434b91863200325c2d1e71b1d252e024894a97070b3c1844b7f9ec606647464b799cee3b140c98f9e96c706540cb8e7096c3064c7584b439cfe064c7ac4b41936e0d7c4ee4b2993be0d7c4de433d867a0ba2591c28505123c0a590c15f23c92c7e8408ee5032e45224b5d081229206547db48fd92d623f47b3496baad2065c0ca8e7291fb30247484699a0a23dac0cc8e948d2f25ac47e46298d2e18a434c4b1d8326398258dd55303a12c6684490e105c63df21f8c3f11fc12c467f39111063e42ea586c35f15c92c260b59552960300dc01d80351cdd29ae10591d114d52b8e744889520a525964b28ae2929701344a548fd91fa3d3c0aa8f5e80af090c02b4a538486294a4a1c9431e992bf6119822f04752b9e0a9815f1cf63f447f48ff3112a3f9a4b2c0e512c92b8e4b280e901c23a3256ec037007200d47334ad5834e3e9a0c8c02b03212b165428b6110bd2b0e00a8d131b9e377444a8da292db25b481c4a35883a4aba519ca3314692ad655a91191ffa0c648664ab5956a3fac1898fda956b0c5418f90bc955f0c5418f90be95470c5418f9020894717442514aa18aaa4a0251ec0491479290e0248a4292cf03944b34a9786263eea4b1c96312cd25ae0ac896a951b054c92e81de92db25b47f2496381d2258a535c5570cb129a611f8247211d294e11e9098948701340258fd8947b012c0238ef6946b4254120912c946708fc12390ae932b01244ca4a1380a6092c04649ed93da3f441728fe693db0b841718fd293cf14fc88449e58ba209a48b64995808e3bd2366c2470d99080e45e820291fb056c0ac81511f7d23de47e88f68b87170c59d496592ca037c0738eaa92cb3a14071903281af259478280d71d0925f64be8995134b038c06e8e4e932b3a3406b8f0a92fb037c07380d91cb9081e103830892db0694794496b82be054c7a940eb809e03ac0464967a7a64f44791496581be036472a48a782aa229a092c243024924a60ac8928824b056c092833692c7036c785496188be505a4afc40722dd256e02a8419011925660fb83a7061525560ac81de92a309e442f494b808e3bf2449c2791125252606d80e11c9d251e20b80072451250e0d29016926f06947ad492f834a3a02494c15d02a23f1a493c15302c23d5a492c0e501c23a1a366c41729f1000e36680030151246e0e29210923313940a6491782d6143a48ac52d1c8d242e72389058d3614b2481c5cd0bb211c217ac00f05ea1962480c04b008e3c0a47fc8ff21c608f484a48ff847e090c845423b91fe08ec1228237218108ee47f90b10476439a47fc239048e090c85c48fd8476091c81048f7a05608e482248ef83de478a476c2e105ca424a3fec1df24c202fa3f6c7ed06c61ff2472c1072bf103060b580c091c7091cad048e182a20c5400e94ff0665237e9a98c8e91b305f4019459d8712167246ac67723e6540c3de463392fa029c51c44a1894218ca469c68b09dd2346989944a919b52041c79482801b0a1c006476d8eda3c7c72a827d1e2521ae16685a11382278434189870bda4dcc4ef45a1859a16844ef85a1059a2784318c65d13ae261c2f7c8cb23f24d922d0c5a106f6288c05989fe8b43274c2d089c3138a26142ff85eb06c6098c28386a50c6217bc3e845a193a60dfc4ce86070ff20b3c1688655058a19443ce85f30bc2261412f83630bda516c352434186c6098c2f685a10681125643588ca82e705cc07d849484eb195413a440184c610022fdd1b523020b2c1bd85fa918f003caea471b8bda1c6a462c26306c646ca461d357242d) (ReplayFast.packedGroup 6 0x3d1a02bd30f08a5007e00f805715ea34b4aa792110386068c57a891b22b23b8c054948911f902a6696907f22f63d2c0b080df01221ff414486252215015e00f80570ff634b4aa791471dc600d40549159202a41fc8bd861f0c4a054c0d3819701be477c8be910b0dfe09144a340a99dc634b4083839f0742442c13d8125071e063c04780a9032e41fa054ccf1015241fc895945515dd04963bf818927e6028c6814057803e1fec8a3805711fa3b8c80a907f22f63ed40a9812522b2069c8ef86f90df61b9436d879b09ee04e2092cee320fe037c696839f0742216c8858cc704f61bda02bc7fb1a5a451c00f925908be015c3669159027634b202bcd2d228e0e7c1d0885b0d9a442c092901520fe45ec7da912b18a213f427f80568ff7007c29a44779e8614fc78742bd857a41e209dc61f1f6a459c003907f22f6405420784b9034e1fec09d83b108ed1fee885907f22f645f47da9167202a039425c82450206253a092d10b22f644ac7da916705c212e409247edaa4e23f238dc38707022702376c66713411b3683f81951f6916d64ed8a04893326042da84988d4f1a0434189c88cdb146c4cd45ef92de0d945d245c39d6a39f418c8e9e8a4f149c07280d91e49149e81a80db1e1912f62e18882896700d441f86a0863b058c366404582aa3f1a00fc01f03020c74022449992fe0e0c4e943dda62a350c50d431d803e060c0c0869b063a1fec68192112532331c25e431d803e060429e402d84d60e341ee401f805a10f400f85f308da0f24ada8d3b1a5a1a6c291953f2aae126415f8607189202bc29e8627103202140e6859307b60a9c33690ef15421964259836d063a217a259cc0f1aaa21aa24cc01f1a5a34ec29e81cd1aae34ec60786a70cce351c4eb87610bde320a15ec1951f61011629e8d2c805b007c6968499057e51e401688fd2a4e0edc0e6853c805b34b434d94790c0e0afc1418523008a00b40e681cb057a0edc231924b292a0a9c19d82690c4e227c2d6822c805b003c69d8c0f0c0e0afc2598d47076e118c45d85a12a4e061c32c830b005a1a345f7820c89670dd464185ed06c6350c4ef40459a76303c3f694c916521a9c5e8923709fa4f247d88d21006e056413d8067131201144c74499803e34b4292869b28f2126465b88fd2a4e14f40e6817f076e186c30885e103f310cc13981f9060912666968d3b181e14f40e68d470dda275c24388ac803f269c00f8497093217cc21e869b298a149c307861f1a06190425986e1006607c4aa481332a21007e24c843d090a43b429e81cd02fe51dca938b05003e0afc62480af054e206430f951111fa093411683db25d2275c52292eb085e17fc64186750bda1aa438d946a803f51dc58284992a4e1214aa488fd003d2c1619d83391a69007e00f8a448e372c1435346ed8e36199c4d089e9140a1bb44f849a7890a1a6c69993f7134e181c6a791470c321b849ef88fd1ab1353e15f82831a664fdc24290ed0a7a068c92c861f11fa353c6acc6a70cce291464189a106c6277a5e8c66716e2268459446a78d4e263225ec4bd22f5269e69993f7090a496447e8a450e36199c4d089e9134e12ec4e8401f885e007c4d08b29134e46a44ef49a18cee13f45e8401fa9ea26844d989d906be007a20dc42108360f1a66bc5ed19ad2c163f086bd0fb61ae4a1a91a316092d5e354923b0bfe18045ab4d5786da21bc6a34abb86da2aea6aac3631905354e1b183691359353e87991491d823ccc52ac24514a9353615583949a8f45548a8853f20b5350e32e93829a7b1a043418c02996f5324a3c88fc856313f4158436f86de32dc27d84f71999312613481d886831ce435c834080f3312403c8fc89a77450c826853f227d34b6696907e9a6b126424b808c9a6702249f54d2f84a245b243bc24110ed34b68bb853f22f5348e08395f29a4351e476f4d1fa41a4bd268ed07f032e55247714d1b89ee0bea68acf1103563f2a681c60f1a0534265558a7f14e202cc54a42078672081a522cd09144529065228a3f01662902689d5490d7533de99288ca840f0b3c1034b6196c23e125a1cb431f912e467a29105224a435c5c8900e8d6319dc3584b1d963a3c3a629cea11ef2064c81446f79f6a442c895907f12aa1bdc5774c1399ee314c1a48c12990f321c0538b16894b1a2c25249dd942e27341a489dc9a23091411e8237210931a663482850512394a634cc691cb52d365a688a51859342e17182791579342668489fe894717cc2ef8271094611d424c80ae9a13278405989d29a0f11cc30785e09a0718642f04017802e2fbc18642638bda098a680c42b084e189a67fc6050b5e162a131c263077933f667e81a7034a3cda67ecfff03523bfa67dc407081a458256acad51eb533e607280df1d6133c6678903701c23a42678c0e501be3aba111c2a70c0e089c11192ce99df005420884051c5d1cfe2e985510b9a155c50a847d0c4d115639f845499cf17e46734ceda826189a674d1812439337e90691a10d4533761448a548e3727644d0871b1319335e2f2885e91cf00a447346098c12561a668c43f019d332e90b8a60998f41fc80a81a51e9507ae20381ea997f09fc0978c6e93af27cc4f889d706922712655c3bb080a0fd2653c75b07e9251637d8944994719749764c5f84fe04bc5484c439fe2413a41ed33b1885)) (q (ReplayFast.packedGroup 6 0x4d0c32e84fb1a861f3c3e492ff0a82150c3b987872302123c24681db0abe1a5491d82472a3e1adc18783150eb610ec1f984ce865f17ac8d69389032e46aa100c5410d2212142c992ee836310d4468413f827e06c4100934f0f9246041988573186108069a787c9236a488c1b58013189a3274164935319aa08041a395df04be07645b5420181924d3c64e87d10eca16dc63f41b181924d3c3e491810362080419783318bfe2c12197d23b071e243464d8c99105a19dc35486010be62d44670826b02f20afca18879c840303240d8934f0f9246041b5820119be232c0c08cd2840303240d8934f0f92460491d87d10e321d941b58c9b18ce326433b85eb0d522bc455985c10b7e029c15f9191089608042428bef192d06c6334934f19c61f3c3c3836f10ae301a09fc0c90cd20dac09f868125ea4bfc9a787cf0f921e1c8c091b5255248ec35486ad0b82180419781b109f6215c9938bd8836330dc0d88bf4865f19a49a787cf0f0e1f443cc81a3067e0d0c27d855f0d2a215c2a18541065e0cc41c581dd082a1d1c3a985a30ac222fc36243438302327a09fc0c916822ca41b58669269e1f3c3e48787244646741a18b2d027d0d0e064934f0f9e1dc41fe878716822ca4334834309f6215c6004343a69e1f248da87d10ece004c1b58c650592577c1a18347170e0dd412f85c1057e07649258c3319152d060648b290cd24d3c3e787c90f0e488c8ce818119e62cb627d885718212ca6334934f0f9e1e1c65684fb10ae2fda22ac37f08aa3292149c4f105252c96331885695930db45634abb86ca2aea09fcc65059204fa253c199228904fe67993c7094e1a8c09f93688a37146c1b58ac8962f0a245bc4b0b83460e840e481c507320e7c7998ff9222a43cc4ed90c6960b20bc3544b039f1e41040c98eb695eb3acc9d1903a95db0d2c945482f8d0220ba575cac917ae19743694ab396a22bc455995ef19352b069db939727122bb2559c36d15e1277638b813101025732489d4c911f91e463c886a88f0b1e143f088ca915b32ec1a48bf8905f19dc3418c048f6f197434847838cce197462245738ae6326a2f2c5e50601196e32d88ca8ed319dc9cf46bf81662cea1fdccad07f6324a338cb5b16b20d24596465b8fb61ae49cb45fb8f0632a228bc37b0d060b2c1b2850d8bf64c7c32d44bb86d60d945cb44a986d60d945ce443b8a9a12a43db439392262ee2064c0c9115909d6a40863c819312440648cd9030233ac2538b170a2e09fc3c2865d0fa61b4a064cb29019234f4248935107260db413a8b0287270e4c9db850d0f921da4667439396162acc30086be84eb2acc3008b04801320bc0bc8393166a5204004879c819312440c085a113ba12440c08671097617cc2d0838f158209ac0bc8607005a0afc21d929304ea0aa40648033290e55cc13f85ed11e2339c1804ac18922060433885a10a1b14343e493b68a1b1a048c0850d27ae1aa2338cb0b16062bd456044bb892206041c7852f15d612ec1358607005a0afc15493ed0a6a521c8858ee304f242b225dc491030219c45e08c7b16ce19a425d8c028ce32bac2d08b410c022db4592867116952bae5858b03158219c45754b418d02141a594c1810921110e2218441001200ca582c36d2bf62c2a57ac66925e9277664a8cdf199d22b613f88ad03022772577c6050d192b8632e9467272d2b7e2288d0290a705c4680850e8afb0ef42be82c510a52a8634688c694f336746b081931a5122765b0903891233b747d7819320e90b4e448889d1d26065473a41fb84de0b4c0fd4a09a23a28248004a419d4a064c7bd4a179e6a445c7fd90f513b64322504c31921a1280e79c911d21f6400486889db81b62fca4e6c289051642da39ac73521d126de30a924a934f323427e8c9a9347249c4948f64920700541e48902934341047b382e32035264e64884fb191925ee5e484fb177d254657284fb15bd16f62de895092df311427d8c3a92a331b427e8c7c832319bc0c88baa929f290452747358e6a426c4a88eba926f07c4a0045d58842557a2e7c5cf0baa189a442d2e9239e5442441c5f319d9216e0ab815d02c63d4a41fc38311091b3e02580471e3918e648584588c2b17442eb8626805355ac014929c8b7b13ec27b8c74826f0c5409b42dd926e3bca0a3c01f028e14d47224147803e176c2ec85cd0ba618542aa8557103214f200fc83f10b6007c8a382dd29921b3c16e8107228e06040c294c5028e00cc2de952727ee40540f7912b0102437468e831913990b7672191471f6a1b344a78a17140626dc340866905ba0b8489589cd1106060450484a70c723e824a7d1470cde1b3413f89cd115a0604441ca0328c251c44bd45a191061682497ce93125e398a4a3cf392002069482e491b812a2f7a367c91b11064d441b68b0b16062c5c56986cf1565246e50b8a03141227342d093510d9e268a456ca17140623c4504488386d60db456043eb87d60db41b28ae090b714f441f81810a691b3e1c286ce907f007c24847fd99fa302cade47fb96820d941b58b9e8df31974a4943eb87d6264a37bc61b076d010e0218c5914f20e1c5ee45a1936e0da44c94527a54a0c0223bc66905920ef222fc15708bd015e07b805724b1117e0b18fbe8277149c81a8f0d207e3f1c5f990268273057c0a98fec824b168418340a988ee) (ReplayFast.packedGroup 6 0x33d4696827f11660e4c4a0812f0f0a21c45af838517f5050e04a8457027e48d40179589028612bc0a883b3073e533c642868b29162c149f3415188ae01f40a881d303ce0e8c1d681b50de60b5c27a855c85af115c0a881b503ce0e8c37983ad027e56242578143004601f40d1863b095a13b416b867511da451c1b5843a82a304fcac4814306e601f422b94c9076e0dd40a891470bde1284254455d95e2451a0a8c13f098a0e8c36683990722068c88a8f9b1ff22c2c3cd86af0dce267c36d815088af06e40e581c700fa068c3b787470752532434b845716062bb45bc847f84860cfc2d18b43163a4fe418a800b08fd115ea64876f0e8e0d3c1d481cb005a05f40bc869d037207340e3807d0346553ca3c80af16a6020404180850be611144b18697105223fc44d8abb0a221e541178605129a161422b894b1242216ca9e9525124633ec3ea80a90ab9216e42d85e911a23d02490cfab223e452c8528c1b200523468a6916919f6264a42dd0fd0bd24402414d48719ea1e5202cc93d00b2217a3fdccdd1e551f5602389931a8e15723cac8af11a22ef43c0d3cb015214fc80890d913b6449a3b7c3730e8f06e40e6807d076e04a4176954911f91bce987924a8d0319dc34189208ac33d4c7ba831f1f11151e2b08f90895b1a74322876e844317cc22d8221061901f62988929036624a40f281e700fa17cc09f81b9095a182c127889f0f02340427544ad925201f41d981e5169606d4a6581b90be6014c1d683a303a604fc26281a30ff61214307845b08a234d45808233049212b4ab282830fc2259c3a388290de61f543ca86810a8e2bac42d92c701c2036c72c48298336067407082b90e461c7c37486d50f3619cc77d44ad827e12b40c088cd02f205f44148230895b17cc2b787e1095a1cd23fdc5f30c4e249c3028b508d034e5c13f44ad910e268c2a2407d925201f429781b3027e14cc0c083ad0766068c0da868080fb24a40d98929075a2d2c256861f027e182c3fd861307460ecc0f281a3037206d45a8807d0d011fee34583f92b2e16bc42144ad895a14c2340c7e1142d12b649483b3036606d40dc83ad034612b450b44bb850a1a02256cb4b027e24a40f2956d037206cc5a88927092e12140e9852d03021fec2f784bb0a2217fc25685450cea50ea5a8d5c70eb12d2e49481e72a911a46888869121d12d069cb8760965b06042964b2986263f7a58bd0c321d20a1c7974b05a7da0a9a4d1c9a30cba1d8257ac16302b63e624b3c96721d12bc63fd85ef0976150c67b87890ec233a2575c417081e44f20d8c1b1228924a6a648928957b01541df8818925304fc2968533125206041b982d2957700dc01c80011eda3dbc33c8ee8925314c44948cf52a9124a62968733157604fc299817f03021a6c24894d5157a182c27181a327da55243f082ed125207148e68a16957b17cc4a692ef27ce068caa487e101060bb4494822f038a285a55dc18106e52ace02389928ad713ac2b584ec880f14fc206840722bd2a5e34e95c0924f17cc2e78470912f249c44b49a3ab521e2a4c9c289258d259e7f089671efa238487045f58bea1a3c57a497b9f02064c7564929a5560eda31dc63b0c8213b2491d1731f5a12e48b149218cfe3082476d0f91e6e446c7ff89db219d133e13f812f1242248c26748d18b4222ca45fcfb1224e42a460d9010917b104c203916a91670a9c1748b5516da337c5be48af9e1e40a47e4904113b640da44dcfc9134241047b388e120b5225e49489a302ae3d3a42bc2ed2a91214640082308e4b1c9415c47eb8fd641c420790608fd7104c20690628f77395c77681931e0d080e10188bd0f751ef618687bd08e2021494b47e186d62aea2b5c68b07fd117e0b0845e87f70fec61c407d80fa11c41ac87b90c96195c3ec42d7a46a15ac118868b05ad1ef666884708edf02543b747bba07e1e660ad815f1ec914a672f85291e191e1635791e923f51b1e36390f08beb17d4825476fa46a1fac0a1818e8c13154c30447478092011c77d452983263bba21dc76110a210ec5ca8b8b0a522e3238cca971f7d1c1e5b18b7e8d8f444c7fb8f3113b64312362c8ed1ede0b7c7c446919e5e3fd44ed90c28d030a2478c45f59f32064c75f45c18d9a451a2dbc27f025e2d7a2d1c8fd15da2c741d58b168ae7431c89a828b1e65158682181931d71133e20986c6891f520491a448d8cae3204276448ba90a3c7a109c21304aa17d4617444b8f0a44e221dcbb7173a02cc5c743fd98520d0e1a48be4865f13ec42b430f9f6241e40c98ede83b713dc4c941b1a28214fc827413f827e076c5d88bc5061e04fc0ed8bb1178a17fc0c08bbf03622f0a187cb9b06ca196c5e14201848e547a0edc13f01920c3c1a181db1a3e4aa43ee87db0ee21ae4100818105260d945d1865d09f633dc1978b98852710bc35142018a6a25ec14941db819204fc1878343116622bc5eb867b0cba13ec2f983fd0bde2e949cb87cf0f921f4c3c391b50d7a157c34a85410a86080420a82470916076c593876f2a3d0ff657587c9244646740c08bca868711145da889711361a045d9865d09f64bfc2a085430e0e1efc97e87bc865f06543dd430f819204fc187834325521f7c3ed87e10eca1ae435e832f175a19743698abc86872ebc5eb865d23ad0c3e5da889711362e9c5d986810bd6))) (q (q (ReplayFast.packedGroup 6 0x1b462eb85d110a519c669993f68b53035c2d485f708ae090c15c87230e3e1cbc36a833707160c5430ece7f0ce63bfa2d4c0d70b5217de88d88ff0ff63ada2d4c457066516260218393834607340e581c707560e4c1d48b0287272c749458b7905120e4c121800b0cf1010e021930f0106175c2ee85d127da1a1c04b809f06e2003c47381870316148c139810d24be33d42eb8399054e4b3c2c487808b43175c2ee85d11a45149e2198b8304e5010e04f83712546010a199c24305724994199447d88b614c222bc15f0c39101e392873086af0d5c8e240438bbe175c2ee85d1013e0dc400786e111ce061c139810105a20434083925f05060afc5bc839925160ea458183090d2e090c1c990ed013a11cc30a8c0d12ca1b4423e85a900862c0434684e109a2101c52192c687272de4121928b01ae1ff415c87230dd204dc5a141db83b6269a1b3c651022657e2094c69b2381027e04f81290aa617342a885d30eaa5524aa7808527f504a604f80f302510d3e67a847e8253027c094869d00fa4f94016834f28f21d54aa4954f0be6020c04082ed02624a441db835501a651b4292818309c611b418785f70c0a33d4186896b045e149c69d82bd0d2e115c0a1868f07260d9c56445278b42149a2f1c51d0a750e4e4b1839303aa41a47b390291e1e40dc01b85e2872709fc0978941254a2fec1c9836b0df10d3e094809f00fa4f94016834f06961d541d494792a92553c04180810a764a4428e84e30c0a33d4117847e8a4f09fc0978527128118ce59c8b3109f62cca30ec15502c63f1a2e5c5cb0cfa1a0c55545cb94de19dc5384545a9ae34346c681991a9112ce0518525031111fe3fe86ea813f11fc04f86550bb604a41ac9399075a5324250d4a51b3111fe069812906960e8c489445f86d60db455f40d38a3a51b204fd39908be0ed423f845f01a604a4259809f085a00b204fc07d02520ecca6593392902082c56e864309421e5c47f8545222a43cc79986f315ea027c559458186d60db451344a18c860ecca65942d0942151628d807d0f2e0dac44544b380fa04a4069845f08fe0ecc99c92212996074c242858121da00b43cb84a10a3616843d7888b0cee198c97f854488ff0e8c22fc0d312250d865e38b1f048a105406b84b300ce47b43c6836704f619d418e8ede861f182c309861c823b183c30c861c81a70eb403e853b299204a41a5939925160d3c34e852503060eac1d48d030ce22de44b28b030e8e30344a4841508be034c101847f00fa0c3c347853f1ece3a4408e863307120e1c1b0447f84fe1a3c187445f9606090c945812900fa00b458e847f008e0a24a9085b704060c3c4c9853f07c90e2e8ad91550d1e446a069c51d12922de45818243181a1d1c4b2812906964a2c0c2833f00fa50b434b845f01a60a0c97785cb0572521c391871f15ba238c3808821106a0ca41c5445f8d2e1e540ea83e50d2e10545818b4300920c540339497050a117a3cacb430092069c1f28e9100ce0e2464346718c16184c54b447fa5162c0c34b87fd08fd117e62994871341054681e8319204504a6a648129076a04a4338845f0eaa147447e405f80be2aea094c12910ae05423c2cd3524b104a60a8807d02524a8c256424f849e2e823c0c8d30a791dbe67a88d687bf1184a51415187be03cc0a846f3a27e104c8a143df80fa239c338851d073a054491093392992117c3f0911504161bcc3a383df213a3e6c8798ec1227644fc2238d0a8e8f17ccada46f380fa054422f922126721604338851d0fc243b4a6483a309431e5c79984a103563fe222fc3ad02a319c428e94c902a219c428e954f06e6117a31dc7fd0c75117eaa487e119ea34ec2484407880e1faa09cc4150826257a022c45f0272011481f46eb85d2050c52446db820e203a366c0f9041d18ce3198a828d3328ac51d8a29069228e2342d1c907fd19c603e818a8c770ba44a744bb929e34241c2837f14bd122e25d848a8c1325ec81a45f59f4e064c82e45efa46a0a9ca45868b0c11168e0e683588ae717bc5888ff50632430a2aecf971d7a064c82444af8ce22cf20ebc1931dc104fe1238bfc80fb12bc03e83a1076a0eac15f813f13ba310209fc07d075618841da87550aba1a641d883a10d0a12bc15f861b0c4a04fc29681810a421f843b085f50d920504ae381d68abb01f41d084af076a0afc4ee44af8b461574257813f0a6601f430d86210c4a184426281a3076a0eac1d882c1057e2c7c47e8815038e04c408393b3029e18eca40929d14662f3c4d28415045228f419a91351a7615cc2f78b32866b2c4c33a8c6b066a1fdc9144675a082065c75b43358dd61cc46358335027a404231dc7e1031e383470586e08bdf2c4418a83131fad168e09f85330a5915763aa807c895f0e8403e422b8b0a08aa16bd2332269050e5de8781115d01f603e81430302068c25794c9095a0b5a257c07d027e050c29988eb28f112a65578c6b1fdd1286250879688af3e3c82081952229050e22b807d034653240a184ad09520e3c25783ad036a1e5c2508fb503323b8a257c07d08ae53240a186ba895b0ea41d988fc8953050c03e94c903460b5e16b83a3075a06d43cb87e1094344548798f331d8210ee1218cdc85af01f4a64815186e623f20a1c07d08ae53240a1838f01e6215c04a83b706b64fb4aa780af005a) (ReplayFast.packedGroup 6 0x4ce0b181611b1104a62ab8555030a169a057c01f038e007c009809f001e02bc34e9359096e19ba057c013003e02bc08ec10d101d02be951935911f902a613f812f12b90166011834e803f0164009809f012a007c16680a9039a05e42d1948128f24c3caa780710c7a4e6440f40a980b2007c04a80a927ee020405740a98bc6004c04f803d0eaa19bc129839f20fa5204a3c954f041a128c2b48614803f016408e93990026007c62080a8803f4fdc48d954700e614cc00f40a983960734009809f001e0edc231952706760b5c094878501fe14ccac480a924be357c6cd81951c1902a6009849105ae04a407f809f09ae1a2c9e58d3b0152256415e8289160a1d841b288c9167d04a60298b0505d21d8443f8875016621ea08ec059012a004c04f800f2546062c0c3839d27ca1b6c01182d100822eac12980ff07ce25641cf8c41160a18ea07fc4f1028d01e60ab91ec80cf15d449a4059a73201641d88013013e003c02c82bf01fe019c08e8bcf102a25f409981070dee18443108129163e0c1420a86af043608b412e8d3b00f2131451e86750ffa091c19a425d828e01540398af30d1a5502116c3050d5e09fc0978bfb15f60db42b9421b813e003c03084d1053504a637082cf059a09cc094411d8c4a016207fc3a100b1034e464896e80b304cc00980592a4e0eda045c4c91495019e6cd8e0d032e349a02cc133020e004c04f800f01a607343bf839f023a0c3c5e7802500b20b349a883050d5e4b2c033801f09c255b451e807906c1019e268853c80b3004c0698bc70266041c0e6877f061e2c7c122811d179e105430a8883004a25941cf839d11ce061c04d80ff0a7a0e54141860705564bbc15c85f10e4e475402c822d04360fe40a7817107c2124444480a9008e1b0a02ccbc7163e0a0c8ea8bcf011608941ff83e1129622240338ae700b1086e04683f9045904ce009939911f9004e1d680128087158ca7684a0803301dc03a8438802700640e383ab0086191c04f82f70caa0ea42e986530b9a004c39f8627061211242778d0129ed004e0218399013e0bdc00c83710752086c30f84f503c233bc6ba84850026174c2ed85510aa6155c1ad954f03960ab41b382310a821e2c3c486b923022d049c68b848033010c1d4809f04ba006432a8a1526b20c2200cc2f704ba136402183990752027c1b882d90bb6158c951801901ae53b410181331605097602182f70752027c32a825d0e7e0c241d586470ba6194c2e68627089213bc0b882fc84bb010c04f82f706e200541e485d90436109c951954f04ba0b0ca89425d80860e6430f8013013e0dc400a83c90bb215442ab835b2546553c876951304ba020c1068ac506ce075458a869886cf09fcae585e518250bde021809f0a7a14d41d4865505ee1cfc18485570aaa20640bd834f80e604aa17bc0430aaa14f429a8015079217642ab88190a3a553c03b80712a25010e1d6804285e71abc5c18228855f47f46508a6921cd0a6e1c5868c825304a4afc414392de13dc4648c4a812f0a6c7824043855e07340d18097020e027c1b8846f05fe0bcc17b804302860eac1b3869b031e023c9cc834e86cf4e642f9810706ce246c0c780a31a0d0d9e04f800f0a66148c2718aef0cb1050e04f8111055e07340d18097020e0dc423782ff05e60bdc021835b0756050c34d818f011e0d3e47f8e1b1a8a19e46ed4143839a492c08881c70346041c04f800f069e48d40c780a31a0614d427084d1094a08c40a188b2869f07340889479038e068c04f800f05b2149429985231a06032432c868d0c0a04a43099547279602a46a382890b510abe3bf809f001e025c17983710316148c32c9359020e12cc47392a308de0bdc021853d07ce135c1cc83ab1a06492c118847e812f4e641d58043012e4fb41cc924b07520d3c0d1809f06e2071caa4954f01060abc91a822905d216dc67a8142855f027c021834f012e51e41d493ed2a92553c2f9869b0a4a14cc29184e308da181455082ae869f0eac1d4809f06e24a8c04f83990086025c9f6924b06e25524aa7880f01060434a32834e812f4e641c9809f06e24a8c021809f06e20e641d483ab1606025c0c585250efe0e7404f800f05b2340c4b280250266026c36c83090a7a0f9c70c92ca82672de4945924b163a0a244408332812f229ca1682028087010c0999427261d010e9cc85d10bae177409980572b564c3c9f68687012e010c2e885df08da18541d482af03e215a462d42af838e1a5c0e689630346027c184805f059e50242998abd01920abc4a593cb0152351c47f8993117e22f4204916882670eac099809f06e211d41b34589882e103c89044758bae17742e8851d11c90d9e04f8371008604cc1cc85d70bba174404f800f0a3a1b840e5958706ce48d413982a70a6a1a2c2f783a7061104ce04f858905fe0bcc17b804306e20eac099438b82e228d4abc858e826717742e885d7020e57e429981c70396073437081a30bbe027c16c80d70da219c4ada849708ea221430f894b026609cc14193f7029e0e2c8718eaf221a441c01a831c87171bac06b88ff05721c8c38f872f0daa18742fb8337062a0e2a375c0d7066617da099c00f006204ca338c5dd0ba2175c08395f90a661b4404f800f0a46196406481c70396073437081a30ce2185437591dd054d1bae13981f50285)) (q (ReplayFast.packedGroup 6 0x85ea4088d884230d2c79a41e18cee31520e0c2dd1ed106864e3834913b1066638d93510931057618e8157a65a41ea066c6dd019901065f48040807b0dc4166803d060e094c1cf9305290217448b64133832a41d2094ca7d06f629ba061cad51ed102ae33b8692815317d4766406986be11da033c60108a900660d1883e802b058c3cc4011889e1752002c5ed0801000e00c8003000a05d428882fd084e0c9a001c003000a00541e485d90b9a00445e9933d00ce01a4a1594cb024e085a034c0031c9200541e48bd317aa111471d80050bb217342a985551aba12e40ae86851c56189403493ef0381019e00a83c9000602aa008c0031c76001400a803b0186392403394cb29da0b640088d7900920c7405440678006392400a8e3b000a357425c80671a4a0ecca618afe8187000c71d8005002a2cbc0338d250186357410794ed105a124410d81290b79030e00180671a4a00540618129888e187c71940c3800638ec00a84b900ce349459780050c8e194c63789e30b7a066470580130d8213b2054c3b31bd9019e9d580048087329c35b4005800a006603980770a220062002c0031b32030c0218015079213c467a9345098a019c099808d084e2f542a9855100064d145a78e49015238cc00a8129000a17f41e7848713dd04ce00a8003169e3924208803b0aa6155c0a7817102ee05ac6ae8ded1af2040c12382b706321c4a094c005002a154409989e8800b33d400240678006010c9a28b4f1c92366406180150792154c2aa8067088a2f5469a8497029e05dc1ff8ded1c56091c2f44067808604a40019345169e392467a8067000b551c00241298006010c9a28b4f1c92154c2a88015082233d41e486470ca6193431f8cc9198a28442cc8a6b05b224ac0018d99018627f4094800480cf15442a989f8808700541e4800300862f4c22285530aa2019c05494b31b3238ec061816103c238ac03484b929323572034c003002a17a431282451bb1010e033804300d104ce1e78a1a8087000c2a9855100ce02a4a598e3b03c200543238653008613dc25c88c9079e35749ba8cda8087005400185530aa2019c05494b31b3238ec0f08e2b077601340b080c3082200ec3128dd9048a01b43a8874b07aa010c262938b0b2a0fd2021c0670006154c2a880a9296638ec0f08cb112d213ec02189fc80d3000c2a98551015252cc6cc8e3b03c238ac026816101860054208803b0c8e194c03485bd0c4a12e446484ef1bb2357443b82450e2e36c416c8129a93e0c3a033c06700063922033c003002a0f2403380ab8c3e2f52033c61f000652cc65f85530aa215546cc8e3b1c66030c0b080672b02107c3d684c516ea0bbc6e282d1099d019e001801504fe04bc2238d250c8e194c0338caf0ac613ba033c003002a111c692856312d10066355801900aa014c02880030aa639246e28e2b12d2019a034c5510aa631c2002c003016a1282001c00300e601dc28880030156001403440ab8032015402886470ca615442a987d9119e526c49c8933126a16547254005800601cc038807500ee176c32a80130a3a055c00240698d56006402a80510aa2154c4038817101a20442ca888c800b147443c4003800a0ed4002862500d2000c002939929aa06841d082bf07d6221c6fb406987560012001c0032732191c32984f129ee1074a7684f2800b000c034816d000a0f849584005943a000c0348005002a0f242ec85cd165e083c3f8852f0c3e11c2034c0030156527c2ab81290aa208441db91d5026614b42ed85d30fe201a2099c5510aae18f2055c005025202ac9cc83608253000c09482ff05ae021c0984129800617342e980ab2732189c2bc83a90266001414d857b002a00ec7258db31be238fc1b3868f10ed02ae00280aa80d315ec6a64005a932000e00183b5000a000c2a88069025209cc56182ad04ee1954139830b0bb60e4c3f083a306b104a603480ab8c3e0cd2034c0f3000500161d6800380d200142a29399000602ac32a85510aa604a450a83072a0e26e44dd89bd13060d3c2ca827d232d04a61d88002815700541e486470ca6154c5bd862316ea5354481841f04fe04bc6608cbf09d2286465783ef191d01a63aa8002800b0eac001c015007615441ef812905ee151414d8273057a2b0c156827710be001420880ab0ab6343c6a582bb02b21c8400194ba800b09dc00a8db51ac634ac9de823d000a056445b83cd00d10e4e2a8885f0aa6260c4cc89970b2a4ef217bc3df0ba6173439986268253174c9cc85db02520e6416b824905520bdc1c983e18fe214b217bc3df0ba64e642e686270e6629e2094c3a905ee04a429643df8c3e0cd459795488727126470e427d84fa34aa07ec0fd084e063215ec0150792154415e42738caa15442ab827304210bde32a82f684e709cc183438b935a26cc4d580b313790d9e00a8551008e34fc69b89571a610d8670880150aa2392c69488951b650d3e00a8da90ab6385219ac9030a610c3e00a803b1b322c846f6427784ee09ec68742f786120dca16bc5510aae0832168c239046e372a15ecd83150a2dcc42f42ad802a154468c8da911263852155c07700e2126a14dc0c31b0e0384686414b89ca052a139c015079217342ab825322d904ce0998aa51b2d097621383de845b0954182421b8c8e194c45141578b464a12091c4b90245) (ReplayFast.packedGroup 6 0x4d4403e418997f206241ad8371176e2be433485ed292506260c482d5259906260d18607071a0afc45d818889a333e481c80e11d250c2e2eb85d101e20c2a261c97512fe130c3e491810d061aa42ff8976898725e4333936512e512062788d2c803f007c24042ef803e0bba10bc01f042d03f600f80fc82e7007c0b940ff803e03fa260c01f1085064600f8190828f007c0a344b3803e34d2250c01f2a5d125e00f8baa8923007c5874487803e130a241c01f0b3d11fe00f8a7a88d3007c3354459803e1d121ffc01f10550fbe00f882286a7007c40f434b803e1302187c01f10310b5e00f88128557007c2344291803e1b62108c01f0b4d063600f818c82a3007c3f34135803e1f92058c01f0f95023600f87c080ef007c3dc4073803e1eaa038c01f0f3900ce00f803280b3007c046405586aa0d62029c3ff061e34b2028c05115460542028c7191f85013e0548547062a2ca2012c9e72209008e24b91248043455c29f9152803f007c1d6801f0766007c1d1802500e601c400f81e907de00841b2836d10ce212c436884f108219dc0c0838526aa2162010c07300e201440f481a3009e0ed423f401f8a26008400f802500b2121c25988cf0522075a010c01f00a600940278051198e01dc399805903820084488890903aa4c2416b890c8043009401180210346061c02a804f00a212842818459034a0654108407780b2009401180210346061c0278051125e07041698193069651ca03ac68d069d014e1a98053250a01d428e82aa80eb254c012807300ea01c403b8053107207541a98907123a126c09a4053803e54ec1ba8053030223ec01281a306a6241c2f589710cba4adc2414053804a0d4c483802100e202c402980510a5e12440e6886d014e23747658e7f063e3a82248c07100e601d403b849110f10d4e039807100ea01dc268835310f2007c248c38f2a75007e0128051003d0d4e21e84d1123a0d4c0128051003e07fc49d8025030223ec1b2953b06ea24c439d88dc86a7254c012851d00b224c4248893b119e0d4c27b873303af41ec0eb8fb289a32474012895300e601c40118021009e01d403b8187250a20e421e81d50776223c05e8f110a3a3c3a259c0c918bd121e012807300aa014403b801f090d1246039805500a201dc29984878a2213aa241c07300e201d403b88390722223a22cc04f00a2251c2ac850287df014c02795f08033116400c435392a613140398055009e01dc2848d1b12610b5e03980770a221242148c291125a13ec48f4291919213dc49c4135890e41d2012c025026a204440d87ff0302243c40440259036009403980710046008402780510fd207a40c38817005a26041c4894707320e7c1a987f91e5a0ca43fa8059060d009601287e9103604d4408923b1006205c32e87dd0f0e1f7c3d0867f0ff20a442998809261a2012148c817101601cc02a805100ee201c28784fb07de13e434a8319200d04d640d86050ffe205c09a865d100e4bd40c08808804b206c02a8053101600944088af30c0a164c40b81350cba1fe4403937f2782157a012c81b24761f7c3b3871d0bf2068c0118021009e061c94284b30efe1474012848510060aac1dd8981017a0e2416b84830b8e187c1f0829106aa15d479d44818226308c0c342ef801e1b6417742d78bfe02f4240428f817a180c14782d70521133e1b18ab8899726f426587c917764e5456344cb937a2f5c03e91811726296a264d0671e7a0694802427784ee250a200cc8900310f0e076820e85570aac01242f588020f7a087c10f09be4cfa0a4c51f031104162b483c305e902660828099029112f620981630d850a8e15181ef25c112ee0f7940a896f0b6403e409989be134c04c44298852227a252c10d03664caa251cc83133512862c38f00892f14fc894421b8fc2086a087c10f24d111de1258476825f09fc09783c487db0fb42cd85768923014494743c599862bec1e28b5f17f60e144fb8601254a0db413f86771945120624087670e850f162488bb9198627dc03e8a91078a31bc26587c92302323c9b08bfa878b125c1e28c3f04d6076224bc9f709222ee49528cb925be1f2491188de89230f149a88c3e878b0cfc24840d981b2039c240438187020d7c1e284e70f921f6c8cc447f80a611fc2b9887488ff122c1d9869088ef1abc42644758d4e1a24503407f964601fa237c65d28d111b6126954c86fb0df44d488ab13c10df644c89c106fe267200cc4bd06fa006453f412982520e0491c8a7c88b3322425d4455970e2d9435f8b4688a7026c37744498cce199466244399d02064c7ad40038006168200fc003003d10560018ade815f000c05742138006084a200c003152d0ffe001863885eb000c17a43f9800631220ecc00303b1015e001805687c3000c68143df800657ca1e8c0031a0d0f3e00188c6879b000cafc41f3800607ca1ddc0031669018600180608727000c1e84367800633821b0c0030dc10d6600184e2869f000c2b243358006497a04cc0030131043e001810e864f000c22c430f8006114a185c0030f610bde00185e085df000c32c41a193fe06844fe42dd9132274216bc23729750b461dd83f4857b19743338ccc856f19dc34189d0855b0d941b68ae485370e7c183427d80fa160213bc68f1e5909ce1b8866e84a717b42f589888437354c4c3835f1305)))) (q (q (q (ReplayFast.packedGroup 6 0x362c049800b1c0a1d3c372875b000235bc02480990a9e15342a581030d661e6c262802900da02fc0568d391b9a024468b80f5003a377c07e818d1c0210746fe847b07e500760008d6f047e08e400e8da71b7623bc6fa40298072362c3a586e30eae1c2c0008d6f00c6039406f80e71b9a345c70080f901fa047c6ef82d91c12091c23080291b4d02fe0008d6f01261e6c2628049013201b40568dcd017e02e46fa40bf81de00046b79501020604dc18f8ddf1b760a643c786af1c2609046d340ad848609146ef957b1c25024e0008d6f009202640d281a71a7237d405c8dcd01ca01b411b8245047a36ec70982a31b4d002e01c8d8b0e961b8c0008d6f0132002c6a88103024612e4090941d05b203e468b807d1c024f9429f8d39034a317a005c54b000235bc3a7875b015a37f401d874b0072362c37286d50eae1d24024809927ee02040b78ddf02c6384c049806d047e08e41218da71b7637340f7858504560a5c14182991bea34e40d38137001602fa056c4c71955024e06f95491a2d00e63ab8715008600e2046d4ef1aa1010e0008d6f0a96103c2068411080a38147008e131bfa05d407d842902e6209c6dd8ddf046a369a01cc74f007600046b780490a9e153401c8d5102061acc0798d17012210b469c4039820e00ec0b6874b025a383c0dc80011ade012404c820f0d9a03546e6806d048608f46ef82f91b4d0006707803902ce00046fc854b037e052c9ac93a92a6e37f46a884c51c0a1024168952b02c100e60218d8b007202349ac8d51000237e404c840f097205843a087750a021314908408da6b235440008df90a96023470080f90126381420784b902c2383c3a7874b0eb61b8c09081012422246426282d11bf9024e0468e0102d624fa046c53f007300e4702400180864d646a88037011a37340008e0101d2026425292d5281e48446c58ddf1c0a131429f8243082604fc3bd87790e161d240569229048e058c6fe804b1b4e384c25d8dba8087071c7074039aa6e383a000c00101263812000c421011a373404c84a51b16054c01c800126b2354407c929102d2377c0ad824301ca013420480432452217426286df09ee05340808120808715342a58409008500e601b80351aa2345c0b280f700b100060008e13082e02346e68245094a362c0ef815a800312946c5808d1b9a34140dd80011b7605646fe803903be090c11e8ddf1b4e07bc2b3884503e500e6682854b006e00e435081bd1aa2369c2c18031020a42ca0efc04d0346039404c854d0a9648a435b86ff0eb60fd426294891aa2073e07c8954837b00e401a8da712c2345a0acc3bf0afe11740ac4001846e00020acd40b0b0a07d49df82f682a702346e684a51b16020c043823302a6056470984291b7600040ddc40902b737f41df93f51c1d05660d1823301ca02642a78549082e00046dd824d0492377c6d381630f4a1d4c38286fd040a12dc0ef40018346039404c8001039e34e2000c04b0a9e152c143821d0d961c4435b86d7000202fa0a9c08725210236312808c827f026428240f98326345c3998e08811b02346c5809301f2131409f94ed1aa2064c68b8e0901ea22d209fcd8b1c02381429f841301ce38146c580990eee141207cc10d011a362c70080931c0a14fc064814c81974ba46fe409396121364707408d8762377c2a58549012638142118483011a056c709813f04a236ec6d380cb267e52240de81bb1aa237d469c82e305161c0a065c0390a9615240a9815903c61d7a049c0f902ce0ec46ef8e010132153c2a584130496284c02c8dbb04660964128804b1c26369c0b180390f461df43a4806d0d96124c06e821d1a2e34e414180930376032a125c41302ce15342a584250832384c6fe81630f461d6c1fa84c504ce383a0e7c1cf1c1d091e2a7854905c608120b1c54b0a921a3c12384170b4905862a6854909720f520adc24b0119056626e8dfd009a02640a9840b07ed054e2a6854b098a13746fe840b07e902660ad8d8b02a635bc0ac8d5102be377c0b08e05029e341404c415b8766377c0b1815b02aa38146a88d6f108e383a232c94727ca3b32227c44f070e0e0c5be444f96660e2460c43fd87660c1a1e8d40f188507366a381cd1a590b6e43489c483330664261406980d217b44cd406993fe127c261865d09f619ec34f87cf0f921dc43b99223097e3e84507818113c202cc03493a50a1501a632e869f0f9e0b6c2e28068872716d4503421782f2085a1c0d345296d0d0e1e8844f11050ca631e807c82fb05f4155863c86433b842538fb285ab2d1c16a87db0d722d1432e936515610b565a288cb16790b1e33086950cc626ca10ac335101d008e0119042831306246398c7518ee48ec3ed86b90cba2ba4962836d13c506260c482d518ee2ea410a83431691085663a82bf070230a4135838d17ca489c1638329070e4dfc10a87dd0e5a0c821a1cc7717524df43ed86b9269e278a16ac2d51501062663a818918520d0c63b418987fa31d463b868b001e0b341c98189069e127498b43fd98ea31dc23284d303020ff2269cc7718da31d45408be509a617b457444d3870e19ec9b94465831231b463a865d25ea31da108c1850962084216ac07d13c506260c48c3d115a32f20c4c9f5197a06245ae8bf9070a32ec23287690fb62be435c86d2831332f44fa8189151e) (ReplayFast.packedGroup 6 0x466c3e887cf0eca1cac08f89eb1446274c1f880f504f246b208fc2b7054904460a98179030204b4297812281f706e41d983ad03660794a7783070c96123206fc31502aa0d5a045c15109d101fe60f885f139e4ee43e49181183a232c5f8407b8c16184c17b4079a53203c41b380d0807b00f41d994ef0cdd00f601e81650d3a051c03c947700f614bc1aa841480f701e4a3b8165007a051c30c860f0a4204d203cc165007a051c19d8339096614c202bca3b14520e14512403d859a00f483e812702ca1a749a8838f2522183c30f8619073e0f8418286af2ada4efc275834b28d900f63128355024e03ec2598057001e4a4413580df059a02c4345826f0a3209c42e88165256205a430f8079007a0c342758111015e1ff42614079a7be003c08382f9006615b403c84c3015e2ffc23e807b00fe1cd4045901915c6417a045c1971d9901fe03f848b032e31a4758407b949a28fc527808b14a101e606b8a3d00f634443fe847d02222224621894302ae105c4a3844f0932075408f8c4700f105a6958947681f7015c093808303d2118a02bc38f04e209bc0a885df042e106c0bc805701f6126c30f817c82cf273478e82851e51015e2eb869d071e015c138826f02a2177c10b841b059a06040d1826b0a32049c03984630966016430f852f01e20ba44c08bc7015e2c7c7a58a551dc5049e19d8087059a19bc18281271a661864307869d00ae187c3128167041a45b4155847d04e20d0a0b3c1f106b223320b2c2cd0af20c1c0bb893e82c7096c1164161869e0e74177415b86da130a0acc7cf0fba462a0a9c07d01b1044e183866f10c6044c2f880f6829b049406c414bab6a520c250413f810611b209dc99f212a0b9488a4137a02a437418c912a8247451c7da82e122550036022813b0d8e065c2e18ead1cfa397c0068e9e824344bc887901721be276c7a6411f9f8239e47e28fcd112a3ee2084c5f308e10416a4088e6817304bc1da80af01720eac62086252a8e34b205cc75501720ed40578104817324141da80af057e0b0c084832301721b243e34109876a042405782bf0246317c08f839b074a04841f58887226d047e08483b50246317c03e80af0756041c09083a1057e0ed437b8611023d04861c7812082470ed4aa38107021202bc15f83ab07620e8430886210c3618940d8836104fa047c166907d060a24dc155853082430ed43aa81d102ca01cc10b8181280614ba08fc36103f2006c17b410b86c2218417a4109876a02bc15f81a30f8e04249ac954702ae1d5408582d9023e07544ca8e93006a0ec431086251e5a250c4be831c823f0ed40ab827f076a0ec4310827682175324084c3b5015e1d541da810587560b4a010c02120b9040ea13954882030dec16586830a19036606c89b5136226fc265844b136503664d889bf020204bc26588cb020606044d680d91365040e09789bf0996232c3ed86b90fba1e1c3ef871d0cba19dc21e85ff0fde1fcc261838b077626041c489b3286a51d437685bb0bda1644244828e8203132c4df89b10bfe19dc32e9303257626ba06cc0b30fb61ae4a1a85b90cce1f743c387df0ece17fc3f787f30cee232491b86ed23e60b1c2c880d90912080207ed0d121f60a1c79c409389620f1a046c08d012503e628d866c817f087c05f40f78efe0f7a07ac66305cd03be32f87c281cf068c20040df8bba0c2a06ac1c318c5032e06d8ab2817f4f9c3de409981320da41af8aca815b297c1b18a288133133c5c4409393820d8c4c2408d86ca0db4565406d86ca0b52035c56100d63ddc18c8f5480d70c541898f50803b12a400e406587120e0c61240638d8a2192021c7a7226d00e66aa8c0e8053191432784ec803b433c2548fff0632446a005c31329c2165c08440018002002c6fc8e0908b614ac28e8e0e8003383c01c801d1c0a551c6a884f1003a381470080011ade131426a80291bf900e67078e090a3a068c29d40298a9a152c0f5401d803a362c01480011ade00e400e842d1b1500e669c81ab074637d2014c01d1b1602340058df9000235bc0148e0f000235bc0818037001637e4024854f0a9a1e6c37386b5011e3824abf8d170122212469c4029898a131c065401d9c0214fc1e288c904fd002e005801d1c0a15242a6840f00510076005854d0a920074014c3d3088a14c4704401d80523804213801d1b1605d407d80590466551c6a88411080a010c7098dfd0e1e05cc41387051bbe091c6d3401d8052380401c8001003a35ba01cc0291c02109c01c92d31bbd00e6704854d0a92002c0318d17007211141e984111c2600a4700845101be551c6a880f9000235bc0818d05089a0b641718da70c1a084a01cc0df005238040008d6f2a8e3544081803b007210146fe85ab1a720f2c4a2406380520974700403981f200046b7804901320cf43128dcc805315342a4800b081a0f4c2238d17088a33d405a401d834a34e48768e0e801700ec0008d6f0eae1d3c3a087150daa1bec01c8d8b0016100c0358065081e103420884051c0a38047098dfd003a37340318d51005203c407b8d391a2e06943398283050e20cc6dd4063800235bc024854f0a9a040c0e786b303460694047810b1a7100a60008d6f0a9e152c0b8847f113e377c3eb8dba803b002c2088e13081a188c700400b8016381400e95471aa1007601d874b0072)) (q (ReplayFast.packedGroup 6 0xfb403186b082c729d4333868303d617fc35487db0d724d94515415f8d06058c3e4918102bd058e9bd93971525009e0b1802703ea299a013c027034a058e094816314ee299c54e9351148e485c3ed86b90cba4d9451841638b964c0490681ea825b0a940f5412982ea19a409686a30f9246040b181eb0cb604a490e412d825a05d20b1c17902ea058c53381eb025a337a0bcc17518be130c9a787c923021f443b3817904d600b40ec80b703d617fc465928d150505e60ba84c3269e1f248c081eb243a232c3d7416382ea130c9a787c92302058a0bac18d0996196c0f54169a26e0eb405441638d06057eaf381ea82a3164c30a414d9182521c9134145a6ca059209fc14502c904ee4c08127871e049603e8371059a4c1400280770c2a058c050817929020604194852d0b620d4c2609479076e549c2564113825e14b469640c180420a2405cc1231e2102662f881508127095c09f407786e200f2039c25b02e901c62208092809b0134367406382be1daa030d04f1e6a06a489b40058c4a0e8405c83b50756001429880ff025e018415f80631a5a456436488e90762188430d94ed00e605341be84230276520469740638c4a0e8405c83b50756001429880ff025e018415f82c1076218840388d4700ee53b4a6484770366007403189c680ef049404c40718a6204bc42a84d909ae0a74117801d138e2744031c9d313860ac44e240058c4a02e41d083ab00c20afc4c0806300e201dc0a080730636085c0de8005148901de03080710be60eac15f82c307420ed4ae6875508e6508406080770b4503060308063076a0e8415f82c300e2573429985f3075602e42358473087e0f040c79235020e05f406c929d076204ea038c06300c20e8405c82bf05820b0c1da852d273210f43aa81090d9206040a0832313ae0df44ad914e80c70eac03080b9076a077c59680fe80c3189409780b9057e0e841da8061046e4e64030812f01720afc1d083b50932351a030c3ab0172130c15f83a1076a13c403884d900c214b4093406189ae0e8405c82bf05821a6c03083b1020a18440898499253a018a038c0b907420eac26182bf05820b0c1da890b2a8e1f1c0b481050762184408980d9253a08d409d810d02d603042968531006601c410741e1862a404a0bec3b1092d0266097817d0a66060404c417d825e03642968d3b1a8e03e444c82b726b6272a04cc1b1004208ac5b881e102fa026211bc499004108b61398394845708b4115423598863cb417081c080730cfc01c4231859a0c12116c369099508ae58684ca80c7018c18180d8844b00240ef4191a7ca026c47e819105a505861eb81608323027c28e8190828b0e1c1c18ab6809b01340038225028a089e04091d2844b0434003408b874e07bc34588010115087e186822512b501360e180068097012c026883b0f3e20c210ec873043a22e41bf88da843b21cc1c2837711f1085618089d0800b0dfc30080051905084e8f88514841f571c049420d89561a6ca078c7902d614449448110840b0d940bb420186c6098a0f9c677093e56dcaac83110f6907ae5438201067e2a2c0f587c9230207cc66585c883e72a24464820514ae2c9453041eb83e607aa102c1f30f7e1ae40f5420194e6298454581f58a2e130a0f9c65d151107ae9b28a2c83d33fec88b8315226d078e4cc899111e2263a013d20323e2009a0f0cb71069202620efc393039f073c4cc81bd007206f40e78a230fc627420e7c1bd094600e432e85ed039e04bc034835d13a5073e32e867b06920a944e241bf8c564d22077d1ef25ae03ba0dec9e10c62277a0ddc4e70fb60d7c8c9923f233106ce16e8a2280cb068c3d78065170d043e007810e820328140808a990366312c3d48ce2836706f45b481b30fb606fc0dd41bd953206f43e4918126fa338a0e3c82f035d06fe9a884cb06d628120ddc6b926f632d20d9ca990366338a080cce30376312c1b28101180906ee03e81bb0fb61ae40ded3b9160d06ee671870d26a22da20d9d37f180906961b284c2831b09f4261417d870a0b520bbc9d502ee0db456d4177985a309c32d8c2a80d301a45114175885605dc02c411b883e046a0b9c44f18bd05c610a88fc82df34ec28e81b082db090c11e9096827704ec61a415d82ba3cb20b4c6110c360d820b2cad302d20594046416995b22b3432d8ad682cb05945688169030228a20b4cad9130a0754567923715ad059656c81e115ad05562ff932282a315b42b885b12abd052620383368167326c6468c3101662fb209ac58d07b2089c400412d86d6130a013c6a30d4a18b431785bb004e0d1a093c7c70ff9048e7a2853f1e9104460bf82ee81fb122c58b40e382ce03f206ecf29035240e206dc0dd01c63c4406d86252071038e9f684d11d26038c312907481bb037483a80e327da3a4a06ecc5720ea03747884025804a40e207dc33502920d3a015c8a128720e145ed4009837203ec03e8153075a04440158009023f275c33484a3043617b408f8a448057079c0f283b503660eb41d183b301f601f44c08153034600ac091837d02ce546410b4123a1a244dc88e9001140643ec41b80cf19663e9a015c6af005644dc88e82df214100ae1be8217290205e40158231045221443458cfe822303ec0a9807d07660e8c1d681b3076a0794088812f13ae086c251866904a6) (ReplayFast.packedGroup 6 0x4fb435d806996de04c201dc375290201749a8826b00d201741359481011100e60008095013600ec01c4089a67210b41d74077813e0042034c3b700d20bb495f406f87520b4a034c093076d01769a8805780fa004201dd339075d00e60d1801100ce4d6416940118076004490880570022077c002803b00ba14e4296910b00721a9c00080691dc609ec13c91470a0e42b41b883a90b7e521c09b80fe80d34fb404a9575198d015e034835b007600440ef805713024d44016838d0dba4afa02bc06900ba00ec000835b0022077c1c4937d0fba1f6c3b987870d7201bc2f6836901b2015c1ee406f8d720174008898f133205940df865d03e62632034c01100ba01bc35385ed00d2017401d8001054a524c4e2406f9332017401d80010cba1a8c3e4918126fe059201dc01103be0174353803b020219740c09301140100ee00881df00ba04bc01d91ff255218044c0935101b210bc4f8898b23361f3c4e28787065d00ee00881df00ba01a497a803b0302272a034c6670cba27f201dc7db0d724d9402e87db0d721f743c38773131a26640df81f2807300440f1805c802301740088039056e4c340d040398022017415b803901b24d444c086010f2100e6008805d056e4d6a008c03b001200e40c089cb00d2036402e8a0d1322466c1b487cf0f921cac3c3918100de03d45bb9217141607f42c989810be215bc1b3801125dd01a602e8683071e00149a88371141a22641db865d179a00f201cc05d037a00e425185ed13ae17fc4628214807704bc02e80010076272c03481bd0e360adc35687db0682128a034c16500ba00042f6806901b2466ca4887d10f921f4c4c0876723021af4303826b06b2270c99089c480d301740cc8d4313a100ee02e800126fe1f6c39c86b900d206f405680d910d600ec129943503124d0c4fe403b81b24d444c0807706e2003c34e8001070e00142f9815b0cde08c4a7686af01624c141d192cb2a8e041ca1393f7147a258caa48089029614b4290851f273201ec01d856a816302c430a868b0b26230c50f88d513f5056e03b800507660e7c19d93050c2a0bf46a39399004102b602e800126fe1f6c35c87dd0f0e1a0c8cd898d051a2662034c05d069218dc4cc405d80ba288c32e899b26ca1f249118a0f26a627ca02ec9f3144627fc464865d025e056c0ef8a0708ea13c4034849f1336068c05693650a7a036402e87ce82b7057c298843d144627fc464865d148a0eec0c0899b130200049b282610c0602f43e887cf0e3a1e1c0b1815b01b1058e4c0800f059a0f9c4e98499245a28820afc12f13e627fc3338a231192057c97389ea82bf057c4ff8a231192199c4f9812f0be610f4475861703fe000452283bb133626042f69365017a1f443e98d411e8e1f1435e84d50a8211e47a0415f83be281c0c08a231336197409784fb26ca1f4c35e85430a82074c242853d0901056e59289d28127024c1d7415986aa000a0a9c255116101662d785ad00b105461ac8d32829344c474d4145a0d2064c25a412d84860522094c65d0891047e33b95b0823b088449340798c3201e2033c067128d0416012851d279503fe4e489cb085e084c351403b8002250ca8b815d09d600ec1df84c881cb068c4458b9507062c9a033c5371a2900ae3b088c900560dba030cc1700cd00fe1b5836d1559009e03083a300c20eb401f809f043601840138001085a039407dd1371ff606ac79a40e5894a018601f809f00c1019e7848fc080c3019c1b98027007e086c000806118c24f9408382d280cf019c04f803e80cf0dcc013800100ce04749f280e480cf03ec1b9802700ce00fa07dc373007e0b4c1b9802700021c5c072c21b1885019e630839f020e0642025c18b0efe1904324851f02e100fe08f80d8804f0dcc01f8005004d00fe03e815306be06f2013c02700fa2912013c153004e01f40de82c910d2019c0dd898106ea43d403e81cf034608941db904f01ca2a347fd942903860a9a013c07d037a054c0ef8533004e0b6c4f94027837a009c5078435266a4d32013ccdf10d2272a000c001004e29c4261802714ba28ec8cd87cf0e56009c54a87b315550006013804b14fe2aac2e5865d01f61f3c3c3803d004e012c53f8aab0cba000407d87cf0f0e1dc42e5803f14e103ee9b28a3a807f09cc08b82cd004e4d445288aab001e2a540138c5f1192296401f91f315360f242c983e70eba2aa43c98aa68003009c0258a7f26a229441b88a9f098628ec2f6836d04c24ee400087d12b3207aa01ec371007a0014192839f0d26054498240ad8cba0dc401e9351000a17b49b2846f0f9e164c3b887870c2a12fc34a9305022e0c94116404b804e0cfc6844027804e012c5318667067e02b40b285ed0b9604b2031c4d10a8e0ccc44e404b83ea009e0258a5f004e04a40078c5f059a298c333806307ce29b491d87db0d720512031ca6f06e20b64532805703da01fa025c15f02c6012c0ad8a2e8097012c013812906b6015c07d86050a7a018c0c180ff07fe09d207fc2d701fe0e8c0824063830a1a6c007864900c503ee0c2869b001e1a3403a80638962121c07d9305074603fa02bc03d000a4d445f78075107a084410481fa8097199c62f802702524d441668683001e0f9c0f585ff02b2012c5ab87870fb61ae4a1a93650b76289451c8057146e207410c866128ea))) (q (q (ReplayFast.packedGroup 6 0x1aa041c07d05b2068c0278165066602940ee8e7901be3a2202dc23b050601f416c8b7900b6116c4f2807901063db40058f72810701f416c81a3029223840058fce80f32904816406b80f2249415c87230dd21d34041879b00d604f2041cff31fd2313c7e84079809e059403f8333014a07744128e8301be21f203ac00500ea4b1c81683a917d501d6a8f92c720620c547de406589be1374038804080bb00f4298404d80220db43b1403d805a019401e40418d36147c088402d809a00b4242806500810156000801102c2025404d8b18808310f40008073073a009c28f869b0be6076430392ef000609b407b92bd003e015403393e5021250140204055873e0e640b0402d805a0134032805500020e5490892cb00cd0156016804d00ca121428f8001002204bc278803b03aa01541cc8605036201d402e402d809a00040328011090a00b403c812f007607540028055073e0e641cb860b0c0a020c042866f26b2551ca1384eb2a920472042c01101f200fc22f8681035d020e00083d102dd01e6000869b090a009c1ca80e7000204bc0108cf5021e0344033402d809a0004039839d0a3e0194242802d257e03540428cf50ad501ce1c6803a805b147c000869b0be600b40ec92ef004e0e74001826d05de046c95e84eb00ce33d40398399092d01360328011087a1a6c242807d030200540bf817b000a013403d860b00f20e441fc830f010658340e8820d07dd020e0e1809d27da0a04084830d07b60e0427540798d36005421e8485009a01ec0bf801100fa060403280830d3610f403d812f000a004403e807700f1020eaa38cf500e6149a03cc17f002201f40c0802500d20e7c1cc81f880ef05fc21e81c3019e4f9c67a810907de1d62026c5f3025e00540028065090a189c9778605009a01dc0e180bf09d501de24280250be64bbc008807d030201a41cf83992ba6071432584eb060e040c08e4069804203043b084af08aa01b432d404d890a17cc977801502f605fc008807d0556019421e9547268a33d4067804d041a5732026c07d073e0e64431401580ca121406484f1002a0014012402b804623dc02882651d2500562428065019201a4159807709e206c40c0801100fa17cc03c86270c0a20f40158021073e008c57e8015009a03a416c801106ca0db416a88f305761c8c39791c50432436a026c0e9082614fc026908306ca0db48f6868f11e901e62428065019201a4159807701d213c40d88181002201f421e869b0b2601ec127802b00420e7c011801506ca050c12182d900220d941b6878305761c8c39791c5066e19f43db8bcd170100ae015836505aa0a1486d4077802201f421e8391076e0cec2f98b1b25de031c9f68491021101a627880c90302004403e82d900ca12141ad83ab07320ea40128021004603a42f9801500d20a0c977812d0666164c18b8ae106de145c069406980ca13c424280c907520eac1cc802103020044015821d00d21214a448351006e008c00a8025048603a4008807d087a1a6c0bf80d52aa6149c060808100f64b1caa4811d027101a624280210ec20d6c9cb87d30de221bc012807d05b2068c034835b022e0bfc0cf82792155005622b94ed002901a68849157202644a462e8fb280cb01a40c08065002203240e9807700f2150c1b78af7105e055203cc78b0f121ae48c08331057a2e04351407787f6076c059882f260e4c2432e8c9080d30e8c032853d075a53bc0008057073a009c1da803900870ecc24b403991ce000400880a1012a00e402140658a3a00240008057004e01941d694ef094a4f0c1fe406580121dba021c0e70085018674083191d45017600880f9007e071c22f4057874600ee00281a300ba00ec1b883b725aa015c01e806680af4d44965403d815e004201dc1a3007a026c06683a903460044009803d00ba1a749f280570076019403c806080cb0044009835b0c26182c085810702d101868ae911d002201849d980a880c3008413f868f22ad00f602e81a3007600f41ad80110026019c9489359010255240b4403d80ba068c1db92d5007901761d980f3012600441d6803b2996027c021405786e200ec034928b002100f603b8066807700ec01e8057000204fc2f6837101ca00440b992df0fa61bc40ea83ab06b6020c1ba869d099a066c8bf8035014a046402e85f325960184032806701ba022494892d5281e042c043860b0c1e1814117907715fa030448092c680cb00441b8809e80c3000408681830a76019a01ec375010600ec03080b10002034495a87c7076e04fc2f6803b06ea0bb403293050cba18542c9960b064a00f431480ab0cfa2324600406180c20004058c375024a0042030c08306ea068c03092d5000a0eda030c03b0106018409f836d0021020e01d8083075a0ecc1da8011267202c400080e5269e1f4c378836b06ea1294a4081d30c86066c09f820b01e627b40d5876c81630ecc049d4ef04e5020e1ba83ad29020ed401d813b002201f416685190c8606e40b3405786e2015a02ec59d0bcd00ee002803b075a00449a8809f0076017400083750126019c9f69351075200441ad8283257e020c0408131052605343e486f50d2e0dd403380b70186151c05881ad203a0c5403140b1834e02b60c98e80812700b402e822725210226008808926b24a440408d1281130044000837500ce) (ReplayFast.packedGroup 6 0x5200ec001001204bc00980d50066072400180070042009c6968005004a0ea40118243043a14849f68965008a05fc34d81a305b25734040801906a2149c0a288e100f602b40154019800200cc0bd812a802b029c02440078002004c06a80330392114c001c005244e000c003401380120e64002800100661c24071800d80120d6c16a8089272e19743e491b5008621bc2f6820119ca18d459d82a5095d0026004800d016a02049fb8001015e17040048530801b000405782d30026000401982b503920032009c00500020edc0138019020e3052004c0010be6002405780331216004c247802f002a175c05083cd190a041c9f682d2802b004c0178009091e00040138005015e04bc23183b70676242c01985f3002a025464293e701d6181c6808052802b00040028009076e004c00a4019815e0b4a00ac52d0fd9004e0008027000a00240578463076e0cec2598033087a549c00981d900324f9c03b88fd002a021200cc001006602bc0978005004e074458d820d00d20092009c005000200241db8027015e549c0978463067612cc30a82fd1a5a05bc1a8802d0265002600080af000200cc009800901420e44013839f03f1004e00080330392071401386510d36004c14d4009800200cc0e481c50012004c1698001006607140e48013005e009c04a80568027000448d800c8013000401983910392009c0978005087a0d64302883d0012551c1f08d2d004a05bc01690d700da0a1c09188a88013000401981c503920e4401383590c0a20f421e817f034600141f0839f12c6125c34b94c5005a2e42000c00500121dfc0c583ad00260004a778035007202840ec839480030e8c1d68009073a004c00f812f000212940e9801d01f500261d694ef0096009c00484f1036e06d40f281e70346129400283b30606013401f82a70ae6006201fc6af049212cc01f404d81e606e406482ad013e0c82025c0090192074c025808d17020ab41a4868306da19744a8930680972b0401383b303a61f243e991b50de2066c0ce8117075a0c1c162804b014e4c740bb404b837206dc1d983ad094a07a40b2404982ee010c43788a519ca2caa021c3452682059201fc607136e0164b06401d840a2e0415684950099006636380fd0c65004e00981b911ce4a8c2528005007e028404d83a307664ce41d78019003900fe0dc839d004e061c0838042806b009c0c38115020e0ecc0b040298bda2cec5a68be304c215f200bd3ed0e8e00b4448400b802e09cc01981c901aa1a5c005401b802e00cc0bd83090cae0b3c29882d68017005c05782d9000a0a0c00582d30752018a00bc07d0076009a005c0af05a602a41d48547062a10e47e54007912e00cc03e82d9000a0a0c9f682d30752013c031400384d6000c04d8107031e072c1348459052a027415085dd0506549c01383b705fe011404d8107031e009c09793ed05b21344003800b020a008c00b8333012600d4030400b820e006c01382d90c3e0f8423e809d111208ec3778283005243ec872908d001642da014c007258e005c2c49128802f04b41998a0909fe0782006c0af006607441cf800d020e02bc002812f031e028c05080172a8e14b40a34017aa8e00a4275807b07c234b408e852e801b00fcaa380af006607441ba812f00fa574c1f784eb289200348e193bf039900360028033034602bc0e8839100fa20f4006804502fe1a6c06b812f05b214840248afd08660f84011811d002e01ac3478120807f00cc0bf869b015e07441c8807d2a8e051c290803f009307e403d403f815e551c0a38521006605fc34d81d1072201f401f81f907c100fe00280af2a8e051c09781b1011a2e0402682ad069214c4069811d05f500ce01d803f00920e641cf8032809300ec01f810718c24d6400080af00cd00fe057803b009200fc013877f00a2012c1cf805480a30e64024c049000200fc03393e500dd012601d818b000200fc03393e5004e0e7404d8291001e0b6434b85470612001409781d52072090c03982830092036c1998379070e0144a318c4d07ce0e9a024c005000240e403393e507ca119482a8fc301c2012403a4073807e000403393e500760064054403f8076503c06a92bd0146028401f803b0efe0014925812f07c20064010403f873201ca01dc00100760e64057803f26b201ce94880812a920b4a01fc001007601cc057839f07320014055803f2a8e0e5c796896d188624bc06b8157048609ec01a819705762654391872720b212f44a1861f20e900fe057800100760e7c1cc807304e6064401f40ab815e000401d839f073201cc9f2810304e600fa052c32728f100fe62181c1007e065478880bd08bd020e03e8083004d027e1b280d2812705b4963408985aa2e1c28b8b3880af0e7c24b401f8002015c013809b01da0f0c00f834d060d0216383855c80d728f419b87312a1e434c80290ff13b63cf200ec229226a00740464033804e0b64000812f000a02bc0ea83b702b21dfc1ce88e70db6041c6309359006624bc4ca80d7014600d4a8b807b00d5020e02b800080d705744a1405b8282053c307861f0c4a01f400782d90346131409781d1065a23a4aa7805b17c20a7c09a868b06b20cd42968e1b1bb637bc06f8d7a80b70a0c03e82d90346111411d82a904d2016c0418b030a5a116c0bd830f00e24db44f283b907d2)) (q (ReplayFast.packedGroup 5 0x2642d94013800610ac0048399001a0004019800702fe1a6c01380af0a42551c03d8527002605ac48b95c700c9004e0e893ed001500361d48008800f000c00080af0a5a551c67a8d12800700040578003000e026c0c78107001a03c42968d12801b000405780030225001e00483a9000648d40178001015e04bc01981a3000a001c642808f001a009401180c104864fe405c400d800202bc0019235006600bc0038c850142028c48a83e0800f0e64004400380120e6400080af000600cc0bd8007001a074404e80130c1e05440954013800e000401980af001a074400180090752009c000809d002600cc0bd869b0612114c1f081ef0885004e34d864b0cae11a41f0400d804e0024a76800d002a0bac009401580122fa4013400d800200cc0068007004e02bc001817f02f6003c1f1808b08b634ccaa94013800e000430f94ed040600cc0e180050026088c30382830012553c06b8027015e000c09781a306b60b6432582f100be006400a9553010e2f842c58abd003a14a43dd836f03b6196c096401d804200041018005008e007c00e4021848a294a00fc047000202bc01981a3057219e4391809103ae151c82c8ee6803b3b1c15787290e6d005601382d9000a00040578009000e553c01981c329da187c0d182f100be0064101800d0a3e14840098223061e106c1dc924b04be181c14180d700061cf41f7906b03ee0cac10f82330936111415c80150e463b1c39b874d0822313c96380471e2d006606b80790c12443c18e8047012d0056013800f00120bc405d82c50002080c00280d7025e0b6415c8723002a14a43dd812d09fe13f43478dd11e7d005615c871f0daa000401981a300120d6c33c80c5086e335c35281290fa20ef4ac788f28027003429094ed000e009c00080af000600cc0bf817b0d36004c29383e0802758141f7933a801b53b400080330386001caa780af000a4a2c58e845922160a24111800c800f00040138033015e04bc004800505b2009401083a9000e070c4b180c129da008c12182b90e3e1b540d18351040600dc0968013002a048c06580c5091213fc8ba40158046090c6968e9328f200f42338f0b0fd6032a009c19308763c42003c12f000a000401380af004a00241d480230486008401981a305b207449f6800706a2238474081931f95001e00080af025e34b4001809d000e07642984007800200cc0bf801880070004019817f025e00241ad801301aa07249f68003000e00843b093970f9246d400e80150033006404080ce802b04bc0028001004a00241d48023048621bc6968521006605fc34d81a306b6009c16c83510a4e238403d8e81023a) (q (ReplayFast.packedGroup 3 0x241cc800d0d36003c30389b7014a002a007c0010006001c019812f004e02bc00280130b9e0054aa3851f00120e64006869b001e0c3c00b84db0f9a2af41e793ed124e006a00bc07111d2571a007c0010006001c019812f004e02bc00280130b9e005402e954700120e64006817b09ea0d6c0078031059e081c020830907ce0bcc9388c7927da082455a8c0902ca005c03f87611582197c07787d100522f9c4798b37086217ea00ac1ff0901004e0048399000e000c27a8027000202bc019835b000a164c215801308b2456400a876110de197457086350402047a00ac2cf0d36003c134922728660fe403d8153074e) (ReplayFast.packedGroup 2 0x880010006049c01d4003a9de000404183b304e500060048001004e00cc0578003000e0014213800b08b20b3c1d49547061207c430781510a21002e00080032a8e00142138009006613d4057934509e24b4c28885310732016a002c00309e200040018007006604bc05780050026173c00a95470c2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30737 : (runProg 6 (evenMask 217) (s30737,get4 s30737 0) p30737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h56 h62 h64 h77 h78 h86 h91 h96 h103 h106 h120 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have good : Claims4 f s30737 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4004 u78 78),(R Z7262 u47 47),(R u1 Z4 1)⟩,⟨Z882,(R Z4868 u78 78),Z882,Z882⟩,⟨Z1815,(R (R (R Z5472 u91 91) u106 106) u127 127),Z1815,Z1815⟩,⟨(R u53 Z2821 53),Z6545,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z168 68),Z4222,(R Z7484 u46 46),(R u68 Z168 68)⟩,⟨Z1101,(R Z4992 u106 106),Z1101,Z1101⟩,⟨(R Z2001 u47 47),(R Z5686 u127 127),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z3011 57),(R Z6761 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z387,(R Z4474 u106 106),(R Z7669 u46 46),Z387⟩,⟨Z1334,(R (R (R Z5156 u86 86) u106 106) u127 127),Z1334,Z1334⟩,⟨Z2264,(R (R Z5861 u124 124) u127 127),Z2264,Z2264⟩,⟨Z3486,(R Z6914 u47 47),Z3486,Z3486⟩⟩,⟨⟨(R u77 Z641 77),(R (R Z4751 u78 78) u86 86),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1569,(R Z5300 u124 124),Z1569,Z1569⟩,⟨Z2647,Z6226,Z2647,Z2647⟩,⟨Z3735,Z7113,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4059,Z7412,(R u65 Z24 65)⟩,⟨Z942,(R (R Z4897 u78 78) u127 127),Z942,Z942⟩,⟨(R u68 Z1857 68),(R (R Z5500 u91 91) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u128 (R u120 Z2903 120) 128),Z6602,(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z4276 u106 106),(R Z7536 u47 47),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1169,(R (R Z5039 u112 112) u124 124),Z1169,Z1169⟩,⟨(R u57 Z2089 57),(R (R Z5731 u103 103) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z6814 u46 46),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z462,(R (R Z4561 u106 106) u112 112),Z7710,Z462⟩,⟨Z1363,(R Z5193 u91 91),Z1363,Z1363⟩,⟨(R u77 Z2330 77),Z6006,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3546,Z6973,Z3546,Z3546⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4774 u78 78) u106 106),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5334,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2681,Z6350,Z2681,Z2681⟩,⟨Z3789,Z7137,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4124 u86 86),(R Z7440 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),Z4923,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1914 117),(R Z5545 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2933 121),Z6682,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z303,(R (R Z4328 u91 91) u103 103),Z7586,Z303⟩,⟨(R u120 (R u96 Z1226 96) 120),(R (R Z5081 u86 86) u112 112),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2160,(R (R Z5769 u106 106) u112 112),Z2160,Z2160⟩,⟨Z3351,(R Z6844 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z526,Z4631,(R Z7756 u47 47),Z526⟩,⟨(R Z1469 u61 61),(R Z5228 u112 112),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6085 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3599,(R Z7018 u46 46),Z3599,Z3599⟩⟩,⟨⟨Z740,(R (R Z4799 u78 78) u91 91),Z740,Z740⟩,⟨(R u65 Z1692 65),(R Z5383 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2729 53),Z6422,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3860,Z7192,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4169 u86 86),Z7462,(R u4 Z152 4)⟩,⟨(R u53 Z1027 53),(R (R Z4955 u91 91) u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1965,(R Z5578 u124 124),Z1965,Z1965⟩,⟨(R u57 Z2949 57),(R Z6727 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4379 u103 103),Z7633,(R u4 Z346 4)⟩,⟨Z1300,(R (R Z5108 u86 86) u112 112),Z1300,Z1300⟩,⟨Z2226,(R Z5810 u127 127),Z2226,Z2226⟩,⟨Z3418,(R Z6875 u47 47),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z564 4),(R Z4697 u124 124),(R Z7799 u46 46),(R u4 Z564 4)⟩,⟨Z1508,(R Z5271 u106 106),Z1508,Z1508⟩,⟨Z2585,(R Z6158 u47 47),Z2585,Z2585⟩,⟨Z3651,Z7073,Z3651,Z3651⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4825 u78 78) u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1761,(R (R Z5428 u91 91) u124 124),Z1761,Z1761⟩,⟨(R u117 Z2752 117),Z6494,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3885,Z7228,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4020 u78 78),(R Z7274 u46 46),(R u1 Z11 1)⟩,⟨Z899,(R (R Z4876 u78 78) u112 112),Z899,Z899⟩,⟨(R u4 Z1827 4),(R (R Z5481 u91 91) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2845 117),(R Z6553 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4249 u127 127),Z7502,(R u68 Z172 68)⟩,⟨Z1137,(R (R Z5009 u103 103) u124 124),Z1137,Z1137⟩,⟨Z2035,(R Z5701 u127 127),Z2035,Z2035⟩,⟨(R u57 Z3015 57),Z6784,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4516 u103 103) u106 106),(R Z7679 u47 47),(R u65 Z421 65)⟩,⟨Z1338,(R (R Z5164 u86 86) u127 127),Z1338,Z1338⟩,⟨(R (R Z2290 u106 106) u112 112),Z5958,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3493,Z6936,Z3493,Z3493⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R (R Z4756 u78 78) u86 86),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨Z1573,(R Z5313 u91 91),Z1573,Z1573⟩,⟨Z2659,Z6306,Z2659,Z2659⟩,⟨Z3758,Z7119,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4076,(R Z7419 u46 46),(R u65 Z29 65)⟩,⟨(R Z964 u91 91),(R (R Z4906 u86 86) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1863 68),(R Z5522 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2914 57),Z6634,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z249,Z4294,(R Z7557 u46 46),Z249⟩,⟨Z1177,(R Z5050 u127 127),Z1177,Z1177⟩,⟨(R u57 Z2097 57),(R (R Z5744 u103 103) u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6820,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4578 u106 106) u124 124),(R Z7724 u47 47),(R Z487 u78 78)⟩,⟨Z1398,(R Z5208 u91 91),Z1398,Z1398⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),(R Z6018 u47 47),(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨Z3564,(R Z6979 u47 47),Z3564,Z3564⟩⟩,⟨⟨Z713,(R (R Z4783 u78 78) u127 127),Z713,Z713⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5353 u106 106),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u120 Z2693 120),Z6362,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3799,Z7143,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4130 u86 86) u91 91),Z7447,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R Z4930 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1945 u46 46),(R Z5552 u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2937 121),(R Z6694 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z321,(R (R Z4344 u91 91) u112 112),(R Z7594 u47 47),Z321⟩,⟨(R u57 Z1242 57),(R (R Z5087 u86 86) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2210 u47 47),(R (R Z5780 u106 106) u124 124),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3357,Z6850,Z3357,Z3357⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4662 u112 112) u124 124),(R Z7764 u46 46),(R Z543 u91 91)⟩,⟨(R (R Z1473 u13 13) u61 61),(R Z5248 u106 106),(R (R Z1473 u13 13) u61 61),(R (R Z1473 u13 13) u61 61)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6110,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3611,(R Z7028 u47 47),Z3611,Z3611⟩⟩,⟨⟨(R u77 Z745 77),(R (R Z4804 u78 78) u91 91),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1712,(R Z5394 u124 124),Z1712,Z1712⟩,⟨(R (R u53 Z2736 53) u61 61),Z6442,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3873,(R Z7198 u46 46),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4186 u86 86) u127 127),Z7468,(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),(R (R Z4959 u91 91) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1969,(R Z5655 u103 103),Z1969,Z1969⟩,⟨(R u62 (R u57 Z2953 57) 62),Z6736,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4396 u112 112),Z7643,(R u4 Z353 4)⟩,⟨Z1311,(R (R Z5128 u86 86) u106 106),Z1311,Z1311⟩,⟨Z2236,(R (R Z5820 u112 112) u124 124),Z2236,Z2236⟩,⟨Z3425,Z6887,Z3425,Z3425⟩⟩,⟨⟨(R u68 Z580 68),(R Z4708 u127 127),(R Z7819 u46 46),(R u68 Z580 68)⟩,⟨(R u62 Z1518 62),(R Z5282 u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2602,Z6182,Z2602,Z2602⟩,⟨Z3691,(R Z7079 u47 47),Z3691,Z3691⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4846 u78 78) u124 124),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1765,(R (R Z5453 u91 91) u127 127),Z1765,Z1765⟩,⟨(R u53 Z2760 53),Z6510,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨(R Z3976 u78 78),Z7240,(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4032 u78 78),(R Z7283 u46 46),(R u1 Z15 1)⟩,⟨(R Z915 u86 86),(R (R Z4883 u78 78) u112 112),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1834 4),(R (R Z5487 u91 91) u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u128 (R u120 Z2894 120) 128),(R Z6558 u47 47),(R u128 (R u120 Z2894 120) 128),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4254 u91 91),Z7512,(R u1 Z176 1)⟩,⟨Z1155,(R (R Z5014 u106 106) u112 112),Z1155,Z1155⟩,⟨(R Z2053 u56 56),(R (R (R Z5714 u103 103) u106 106) u124 124),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3073 u64 64),(R Z6789 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4528 u103 103) u112 112),Z7688,(R u65 Z428 65)⟩,⟨Z1344,(R (R Z5172 u86 86) u112 112),Z1344,Z1344⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z5978,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3501,(R Z6943 u47 47),Z3501,Z3501⟩⟩,⟨⟨(R u77 Z651 77),(R (R Z4760 u78 78) u86 86),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u96 Z1587 96),(R (R Z5320 u91 91) u112 112),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2665,Z6318,Z2665,Z2665⟩,⟨Z3762,(R Z7125 u47 47),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4103,Z7425,(R u65 Z33 65)⟩,⟨(R Z969 u91 91),(R Z4913 u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1874 53),(R Z5533 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2920 57),Z6654,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4310 u127 127),Z7567,(R Z277 u86 86)⟩,⟨Z1181,(R Z5059 u86 86),Z1181,Z1181⟩,⟨(R u121 Z2126 121),(R Z5755 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z6826 u47 47),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4588 u106 106) u127 127),Z7733,(R (R Z492 u78 78) u106 106)⟩,⟨Z1410,(R Z5213 u91 91),Z1410,Z1410⟩,⟨(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),Z6046,(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126)⟩,⟨Z3585,Z6996,Z3585,Z3585⟩⟩,⟨⟨(R Z730 u47 47),(R (R Z4788 u78 78) u103 103),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5364 u103 103),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u120 Z2704 120),(R Z6386 u46 46),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3830,(R Z7163 u46 46),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4142 u86 86),Z7451,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4936 u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1952,(R Z5565 u127 127),Z1952,Z1952⟩,⟨(R u121 Z2941 121),Z6717,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4350 u91 91),(R Z7602 u47 47),(R Z332 u103 103)⟩,⟨(R u121 Z1271 121),(R (R Z5094 u86 86) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,Z5791,Z2216,Z2216⟩,⟨Z3376,(R Z6859 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4671 u112 112) u127 127),(R Z7783 u46 46),(R u4 Z548 4)⟩,⟨Z1484,(R Z5259 u103 103),Z1484,Z1484⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6129,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3633,Z7040,Z3633,Z3633⟩⟩,⟨⟨Z756,(R (R (R Z4810 u78 78) u91 91) u124 124),Z756,Z756⟩,⟨Z1734,(R (R Z5402 u112 112) u127 127),Z1734,Z1734⟩,⟨(R u117 Z2741 117),Z6456,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3877,Z7204,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4194 u91 91),Z7474,(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),(R (R Z4965 u91 91) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1973,(R Z5666 u106 106),Z1973,Z1973⟩,⟨(R u121 Z2981 121),Z6742,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4401,Z7647,(R u68 Z367 68)⟩,⟨Z1319,(R (R Z5139 u86 86) u103 103),Z1319,Z1319⟩,⟨Z2240,(R Z5831 u127 127),Z2240,Z2240⟩,⟨Z3456,(R Z6897 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4728 u124 124) u127 127),(R (R Z7827 u46 46) u47 47),(R u68 Z587 68)⟩,⟨(R u96 Z1527 96),Z5287,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2611,Z6194,Z2611,Z2611⟩,⟨Z3710,(R Z7091 u46 46),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4856 u78 78) u103 103) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R (R Z5458 u91 91) u103 103),Z1787,Z1787⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6522 u47 47),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨(R Z3986 u78 78),(R Z7245 u47 47),(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4046 u78 78) u127 127),Z7402,(R u65 Z20 65)⟩,⟨Z935,(R Z4889 u78 78),Z935,Z935⟩,⟨(R u68 Z1848 68),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u128 (R u120 Z2899 120) 128),Z6581,(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4270 u103 103),Z7520,(R u65 Z208 65)⟩,⟨Z1161,(R Z5026 u124 124),Z1161,Z1161⟩,⟨(R u120 Z2072 120),(R Z5720 u103 103),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3078 u64 64),(R Z6802 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z452,(R (R Z4544 u103 103) u124 124),Z7699,Z452⟩,⟨Z1349,(R (R Z5180 u86 86) u124 124),Z1349,Z1349⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u47 47) u61 61),Z5990,(R (R (R (R Z2319 u13 13) u46 46) u47 47) u61 61),(R (R (R (R Z2319 u13 13) u46 46) u47 47) u61 61)⟩,⟨Z3531,Z6961,Z3531,Z3531⟩⟩,⟨⟨Z669,(R (R (R Z4765 u78 78) u86 86) u124 124),Z669,Z669⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5330 u106 106),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2670,(R Z6334 u46 46),Z2670,Z2670⟩,⟨Z3780,Z7132,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4118 u127 127),(R Z7431 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4918 u86 86) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1888 53),(R (R Z5541 u103 103) u127 127),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6673 u46 46),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z289,(R Z4315 u91 91),Z7576,Z289⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5073 u86 86) u91 91),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2151,(R (R Z5761 u106 106) u112 112),Z2151,Z2151⟩,⟨Z3331,(R Z6836 u47 47),Z3331,Z3331⟩⟩,⟨⟨Z515,(R Z4612 u124 124),Z7739,Z515⟩,⟨(R u96 Z1431 96),(R (R Z5219 u91 91) u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6061,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3591,(R Z7006 u47 47),Z3591,Z3591⟩⟩,⟨⟨(R u77 Z735 77),(R Z4793 u78 78),(R u77 Z735 77),(R u77 Z735 77)⟩,⟨Z1659,(R (R Z5375 u106 106) u112 112),Z1659,Z1659⟩,⟨(R u53 Z2724 53),Z6406,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3840,Z7188,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4160 u86 86),Z7456,(R u4 Z144 4)⟩,⟨(R u68 Z1015 68),(R Z4945 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1959,(R (R Z5571 u112 112) u127 127),Z1959,Z1959⟩,⟨(R u121 Z2945 121),Z6721,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4366 u91 91) u127 127),(R Z7623 u46 46),(R u4 Z339 4)⟩,⟨Z1288,(R (R (R Z5101 u86 86) u91 91) u127 127),Z1288,Z1288⟩,⟨Z2222,(R (R Z5801 u112 112) u127 127),Z2222,Z2222⟩,⟨Z3412,Z6869,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z557 4),(R Z4689 u127 127),(R (R Z7791 u46 46) u47 47),(R u4 Z557 4)⟩,⟨Z1495,(R (R Z5265 u103 103) u124 124),Z1495,Z1495⟩,⟨Z2560,Z6146,Z2560,Z2560⟩,⟨Z3641,(R Z7049 u46 46),Z3641,Z3641⟩⟩,⟨⟨Z767,(R (R Z4816 u78 78) u106 106),Z767,Z767⟩,⟨Z1739,(R (R Z5420 u91 91) u103 103),Z1739,Z1739⟩,⟨(R u117 Z2747 117),(R Z6478 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3881,Z7220,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4199,(R Z7479 u46 46),(R u68 Z164 68)⟩,⟨Z1088,(R Z4972 u112 112),Z1088,Z1088⟩,⟨Z1978,Z5672,Z1978,Z1978⟩,⟨(R u57 Z3001 57),Z6749,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4419 u127 127),(R Z7656 u46 46),(R u68 Z377 68)⟩,⟨Z1328,(R (R Z5149 u86 86) u106 106),Z1328,Z1328⟩,⟨Z2245,(R (R Z5844 u112 112) u124 124),Z2245,Z2245⟩,⟨Z3469,Z6905,Z3469,Z3469⟩⟩,⟨⟨(R u77 Z637 77),(R (R Z4741 u78 78) u106 106),(R Z7838 u46 46),(R u77 Z637 77)⟩,⟨Z1565,(R Z5293 u112 112),Z1565,Z1565⟩,⟨Z2635,(R Z6218 u46 46),Z2635,Z2635⟩,⟨Z3729,(R Z7103 u46 46),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4862 u78 78) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1799,(R (R Z5465 u91 91) u106 106),Z1799,Z1799⟩,⟨(R u53 Z2817 53),Z6537,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨(R (R Z3992 u78 78) u91 91),(R Z7253 u46 46),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4008 u78 78) u103 103),(R Z7268 u46 46),(R u1 Z8 1)⟩,⟨Z885,(R (R Z4869 u78 78) u112 112),Z885,Z885⟩,⟨Z1818,(R (R Z5474 u91 91) u112 112),Z1818,Z1818⟩,⟨(R u53 Z2822 53),Z6546,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4226 u112 112),(R Z7486 u47 47),(R u68 Z169 68)⟩,⟨Z1129,(R Z4999 u124 124),Z1129,Z1129⟩,⟨(R Z2002 u47 47),(R Z5687 u112 112),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z3012 57),Z6779,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4491,(R Z7674 u46 46),(R u1 Z389 1)⟩,⟨Z1335,(R (R Z5158 u86 86) u112 112),Z1335,Z1335⟩,⟨Z2266,(R (R Z5867 u124 124) u127 127),Z2266,Z2266⟩,⟨Z3488,Z6933,Z3488,Z3488⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z4752 u78 78) u86 86),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1570,(R Z5302 u127 127),Z1570,Z1570⟩,⟨Z2648,Z6294,Z2648,Z2648⟩,⟨Z3737,(R Z7114 u46 46),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4060,Z7414,(R u65 Z25 65)⟩,⟨Z944,(R (R (R Z4902 u78 78) u124 124) u127 127),Z944,Z944⟩,⟨(R u68 Z1859 68),(R (R Z5502 u91 91) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2904 120),(R Z6614 u46 46),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z4278,Z7537,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1172,(R (R Z5041 u112 112) u127 127),Z1172,Z1172⟩,⟨(R u57 Z2091 57),(R (R (R Z5735 u103 103) u112 112) u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z6815 u47 47),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z464,(R (R Z4563 u106 106) u112 112),(R Z7719 u46 46),Z464⟩,⟨Z1367,Z5194,Z1367,Z1367⟩,⟨(R u77 Z2334 77),Z6010,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3547,Z6976,Z3547,Z3547⟩⟩,⟨⟨Z705,(R (R Z4777 u78 78) u112 112),Z705,Z705⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5337 u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R Z2689 u56 56),Z6354,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3793,Z7139,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4126 u86 86),(R Z7441 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R Z4926 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1917 117),(R Z5546 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2934 121),(R (R Z6689 u46 46) u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z304,(R (R Z4330 u91 91) u106 106),Z7588,Z304⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5082 u86 86),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R Z2162 u46 46),(R (R (R Z5773 u106 106) u112 112) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3352,(R Z6845 u47 47),Z3352,Z3352⟩⟩,⟨⟨Z532,(R Z4638 u124 124),(R Z7759 u46 46),Z532⟩,⟨(R (R Z1470 u13 13) u61 61),Z5229,(R (R Z1470 u13 13) u61 61),(R (R Z1470 u13 13) u61 61)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6086 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3601,(R Z7023 u46 46),Z3601,Z3601⟩⟩,⟨⟨(R u77 Z742 77),(R (R Z4801 u78 78) u91 91),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u65 Z1694 65),(R Z5387 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2731 53),Z6426,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3861,Z7193,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4171 u86 86),Z7463,(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),(R (R Z4956 u91 91) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1966,(R Z5580 u127 127),Z1966,Z1966⟩,⟨(R u57 Z2950 57),(R Z6728 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4382 u106 106),(R Z7639 u46 46),(R u4 Z347 4)⟩,⟨Z1302,(R Z5109 u86 86),Z1302,Z1302⟩,⟨Z2232,(R (R Z5815 u124 124) u127 127),Z2232,Z2232⟩,⟨Z3420,(R (R Z6878 u46 46) u47 47),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z566 4),(R Z4705 u127 127),(R Z7804 u46 46),(R u4 Z566 4)⟩,⟨(R u62 Z1509 62),(R (R Z5274 u106 106) u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2598,Z6162,Z2598,Z2598⟩,⟨Z3674,Z7076,Z3674,Z3674⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4839 u78 78) u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1762 u106 106),(R (R Z5430 u91 91) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2753,Z6498,Z2753,Z2753⟩,⟨Z3886,Z7229,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4024 u78 78) u112 112),(R Z7275 u47 47),(R u1 Z12 1)⟩,⟨(R Z911 u86 86),(R Z4877 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1828 4),(R Z5482 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u128 (R u120 Z2890 120) 128),(R Z6554 u46 46),(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4250 u127 127),(R Z7508 u46 46),(R u68 Z173 68)⟩,⟨Z1146,(R (R Z5011 u103 103) u127 127),Z1146,Z1146⟩,⟨Z2039,(R (R Z5706 u124 124) u127 127),Z2039,Z2039⟩,⟨(R u121 Z3039 121),Z6786,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4519 u103 103),(R (R Z7682 u46 46) u47 47),(R u65 Z422 65)⟩,⟨Z1339,(R (R Z5165 u86 86) u112 112),Z1339,Z1339⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z5962,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3495,Z6940,Z3495,Z3495⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R (R (R Z4757 u78 78) u86 86) u103 103),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨(R Z1574 u32 32),(R (R Z5316 u91 91) u103 103),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2660,Z6309,Z2660,Z2660⟩,⟨Z3759,Z7120,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4080 u103 103),Z7421,(R u65 Z30 65)⟩,⟨Z966,(R Z4907 u86 86),Z966,Z966⟩,⟨(R u68 Z1864 68),(R Z5529 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2916 57),(R Z6638 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z250,Z4296,(R Z7558 u47 47),Z250⟩,⟨Z1178,(R (R Z5055 u124 124) u127 127),Z1178,Z1178⟩,⟨(R u121 Z2121 121),(R (R Z5746 u103 103) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6823,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4579 u106 106) u124 124),(R (R Z7727 u46 46) u47 47),(R (R Z488 u78 78) u106 106)⟩,⟨Z1403,(R Z5210 u91 91),Z1403,Z1403⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6022,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3566,(R Z6988 u46 46),Z3566,Z3566⟩⟩,⟨⟨Z722,(R (R Z4784 u78 78) u91 91),Z722,Z722⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5356 u112 112),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2696,Z6366,Z2696,Z2696⟩,⟨Z3800,(R Z7148 u46 46),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4132 u86 86) u91 91),Z7448,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),Z4931,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1948 u46 46),(R Z5556 u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2938 121),(R Z6702 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z328,(R Z4345 u91 91),Z7595,Z328⟩,⟨(R u57 Z1248 57),(R (R Z5088 u86 86) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2212 u47 47),(R (R Z5782 u106 106) u127 127),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3359,(R Z6852 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4664 u112 112) u124 124),(R Z7772 u46 46),(R Z544 u91 91)⟩,⟨(R u77 Z1476 77),(R Z5251 u112 112),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6114,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3613,(R (R Z7031 u46 46) u47 47),Z3613,Z3613⟩⟩,⟨⟨(R u77 Z746 77),(R (R Z4805 u78 78) u91 91),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨Z1723,(R Z5396 u127 127),Z1723,Z1723⟩,⟨(R u117 Z2737 117),Z6450,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3874,(R Z7199 u47 47),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4187 u86 86) u127 127),Z7469,(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),(R Z4960 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1970,(R (R Z5662 u103 103) u127 127),Z1970,Z1970⟩,⟨(R u57 Z2954 57),Z6737,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4397,Z7644,(R u68 Z361 68)⟩,⟨Z1315,(R (R Z5131 u86 86) u112 112),Z1315,Z1315⟩,⟨Z2237,(R (R Z5822 u112 112) u127 127),Z2237,Z2237⟩,⟨Z3427,Z6889,Z3427,Z3427⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4725 u124 124) u127 127),(R Z7823 u46 46),(R u68 Z581 68)⟩,⟨(R u62 Z1519 62),(R Z5284 u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2607,Z6186,Z2607,Z2607⟩,⟨Z3692,Z7080,Z3692,Z3692⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4848 u78 78) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,(R (R (R Z5454 u91 91) u103 103) u106 106),Z1770,Z1770⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6514,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,⟨(R (R Z3978 u78 78) u86 86),Z7242,(R (R Z3978 u78 78) u86 86),(R (R Z3978 u78 78) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4038 u78 78) u124 124),(R Z7284 u47 47),(R u1 Z16 1)⟩,⟨(R Z916 u86 86),(R (R Z4884 u78 78) u112 112),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1836 4),(R (R Z5488 u91 91) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u128 (R u120 Z2896 120) 128),Z6561,(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨(R u65 Z202 65),Z4258,Z7513,(R u65 Z202 65)⟩,⟨Z1156,(R (R Z5018 u106 106) u124 124),Z1156,Z1156⟩,⟨(R Z2055 u56 56),(R (R (R Z5716 u103 103) u106 106) u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3074 u64 64),(R Z6790 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4531 u103 103),Z7692,(R u77 (R u65 Z430 65) 77)⟩,⟨Z1346,(R (R Z5173 u86 86) u112 112),Z1346,Z1346⟩,⟨Z2295,Z5982,Z2295,Z2295⟩,⟨Z3503,Z6947,Z3503,Z3503⟩⟩,⟨⟨Z663,(R (R (R Z4761 u78 78) u86 86) u112 112),Z663,Z663⟩,⟨Z1593,(R (R Z5324 u91 91) u124 124),Z1593,Z1593⟩,⟨Z2666,Z6322,Z2666,Z2666⟩,⟨Z3763,Z7128,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4104,Z7428,(R u65 Z34 65)⟩,⟨Z970,(R (R Z4914 u86 86) u112 112),Z970,Z970⟩,⟨(R u53 Z1879 53),(R (R Z5535 u103 103) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2921 57),(R Z6658 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4311 u127 127),Z7568,(R (R Z279 u78 78) u86 86)⟩,⟨Z1182,(R (R Z5066 u86 86) u112 112),Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R Z5756 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,Z6829,Z3317,Z3317⟩⟩,⟨⟨Z493,Z4600,Z7736,Z493⟩,⟨(R Z1415 u32 32),(R (R Z5215 u91 91) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2440,Z6050,Z2440,Z2440⟩,⟨Z3586,(R Z6997 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R u77 Z732 77),(R (R Z4789 u78 78) u106 106),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5370 u103 103) u124 124),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R Z2716 u124 124),(R Z6390 u47 47),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3833,(R Z7164 u47 47),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4143 u86 86),Z7453,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4937 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1954,(R Z5566 u112 112),Z1954,Z1954⟩,⟨(R u121 Z2942 121),Z6718,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z333 u103 103),(R (R Z4358 u91 91) u124 124),(R Z7609 u47 47),(R Z333 u103 103)⟩,⟨(R u121 Z1279 121),(R (R (R Z5095 u86 86) u91 91) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R Z5793 u124 124),Z2219,Z2219⟩,⟨Z3378,Z6863,Z3378,Z3378⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4672 u112 112) u127 127),(R Z7784 u47 47),(R u4 Z551 4)⟩,⟨(R u77 Z1485 77),(R Z5260 u103 103),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6130,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3635,Z7042,Z3635,Z3635⟩⟩,⟨⟨Z758,(R (R (R Z4812 u78 78) u91 91) u127 127),Z758,Z758⟩,⟨Z1735,(R Z5407 u127 127),Z1735,Z1735⟩,⟨(R u117 Z2742 117),Z6458,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3878,Z7205,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4195 u91 91),(R Z7475 u46 46),(R u68 Z161 68)⟩,⟨(R Z1070 u86 86),(R Z4968 u103 103),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1974,(R Z5667 u106 106),Z1974,Z1974⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z6744 u46 46),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u68 Z371 68),Z4403,(R Z7648 u46 46),(R u68 Z371 68)⟩,⟨Z1320,(R (R (R Z5141 u86 86) u103 103) u112 112),Z1320,Z1320⟩,⟨Z2241,(R (R Z5836 u124 124) u127 127),Z2241,Z2241⟩,⟨Z3458,(R Z6898 u47 47),Z3458,Z3458⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4733 u78 78) u86 86),(R Z7833 u46 46),(R u68 Z589 68)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),(R Z5289 u124 124),(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,⟨Z2613,Z6198,Z2613,Z2613⟩,⟨Z3719,Z7095,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4858 u78 78) u103 103) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R (R Z5459 u91 91) u103 103),Z1788,Z1788⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6526,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨(R Z3987 u78 78),Z7246,(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4048 u78 78) u127 127),(R Z7407 u46 46),(R u65 Z21 65)⟩,⟨Z938,(R (R Z4891 u78 78) u124 124),Z938,Z938⟩,⟨(R u68 Z1851 68),(R Z5494 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u128 (R u120 Z2900 120) 128),(R Z6588 u46 46),(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R Z4271 u103 103),Z7522,(R u77 (R u65 Z212 65) 77)⟩,⟨Z1163,(R Z5028 u127 127),Z1163,Z1163⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z5722 u103 103) u124 124),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6806,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z453,(R (R Z4551 u103 103) u127 127),(R Z7701 u46 46),Z453⟩,⟨Z1352,(R (R Z5182 u86 86) u127 127),Z1352,Z1352⟩,⟨(R (R (R Z2320 u13 13) u46 46) u61 61),Z5994,(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R (R Z2320 u13 13) u46 46) u61 61)⟩,⟨Z3536,(R Z6967 u46 46),Z3536,Z3536⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R (R (R Z4767 u78 78) u86 86) u127 127),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨(R u96 Z1637 96),Z5331,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2674,(R Z6336 u46 46),Z2674,Z2674⟩,⟨Z3784,(R Z7133 u46 46),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4119 u127 127),Z7434,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4920 u86 86) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),(R Z5542 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2930 121),(R Z6674 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z290,(R Z4322 u91 91),Z7578,Z290⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5074 u86 86),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2157 u46 46),(R (R Z5765 u106 106) u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3333,Z6839,Z3333,Z3333⟩⟩,⟨⟨Z517,(R Z4620 u127 127),(R Z7744 u46 46),Z517⟩,⟨(R u96 Z1432 96),(R (R Z5221 u91 91) u127 127),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6062,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3593,Z7007,Z3593,Z3593⟩⟩,⟨⟨Z736,(R Z4794 u78 78),Z736,Z736⟩,⟨(R u1 Z1663 1),(R (R Z5379 u106 106) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2725 53),Z6409,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3854,Z7189,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4164 u86 86) u112 112),(R Z7457 u46 46),(R u4 Z145 4)⟩,⟨(R u68 Z1016 68),(R Z4949 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1961,Z5572,Z1961,Z1961⟩,⟨Z2946,Z6722,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4367 u91 91) u127 127),(R Z7624 u47 47),(R u4 Z340 4)⟩,⟨Z1291,(R Z5103 u86 86),Z1291,Z1291⟩,⟨Z2223,(R Z5804 u124 124),Z2223,Z2223⟩,⟨Z3413,(R Z6870 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z560 4),(R Z4690 u127 127),(R Z7792 u46 46),(R u4 Z560 4)⟩,⟨Z1500,(R (R Z5267 u103 103) u127 127),Z1500,Z1500⟩,⟨Z2576,Z6150,Z2576,Z2576⟩,⟨Z3642,(R Z7050 u47 47),Z3642,Z3642⟩⟩,⟨⟨Z771,(R Z4817 u78 78),Z771,Z771⟩,⟨Z1744,(R (R Z5421 u91 91) u106 106),Z1744,Z1744⟩,⟨(R u117 Z2748 117),(R Z6480 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3882,Z7221,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4200,(R Z7480 u47 47),(R u68 Z165 68)⟩,⟨Z1090,Z4973,Z1090,Z1090⟩,⟨Z1984,(R Z5673 u112 112),Z1984,Z1984⟩,⟨(R u57 Z3002 57),Z6753,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4420 u127 127),(R Z7657 u47 47),(R u68 Z378 68)⟩,⟨Z1329,(R (R (R Z5150 u86 86) u106 106) u112 112),Z1329,Z1329⟩,⟨Z2248,(R (R Z5846 u112 112) u127 127),Z2248,Z2248⟩,⟨Z3470,Z6907,Z3470,Z3470⟩⟩,⟨⟨(R u77 Z638 77),(R (R Z4744 u78 78) u112 112),(R (R Z7843 u46 46) u47 47),(R u77 Z638 77)⟩,⟨Z1566,(R (R Z5295 u112 112) u124 124),Z1566,Z1566⟩,⟨Z2637,(R Z6220 u46 46),Z2637,Z2637⟩,⟨Z3730,Z7107,Z3730,Z3730⟩⟩,⟨⟨Z859,(R (R Z4863 u78 78) u106 106),Z859,Z859⟩,⟨Z1805,(R (R (R Z5466 u91 91) u106 106) u112 112),Z1805,Z1805⟩,⟨(R u53 Z2818 53),Z6538,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨(R Z3994 u78 78),(R Z7254 u47 47),(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4012 u78 78) u106 106),(R Z7269 u47 47),(R u1 Z9 1)⟩,⟨Z888,(R (R Z4873 u78 78) u124 124),Z888,Z888⟩,⟨(R u4 Z1822 4),(R (R Z5478 u91 91) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6549,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z170 68),Z4230,Z7499,(R u68 Z170 68)⟩,⟨Z1134,(R Z5001 u127 127),Z1134,Z1134⟩,⟨Z2030,(R (R Z5690 u112 112) u124 124),Z2030,Z2030⟩,⟨(R u57 Z3013 57),Z6781,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4496,(R Z7675 u47 47),(R u65 Z415 65)⟩,⟨Z1336,(R Z5159 u86 86),Z1336,Z1336⟩,⟨Z2267,Z5914,Z2267,Z2267⟩,⟨Z3489,Z6934,Z3489,Z3489⟩⟩,⟨⟨(R u77 Z645 77),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1571,(R Z5306 u127 127),Z1571,Z1571⟩,⟨Z2649,Z6298,Z2649,Z2649⟩,⟨Z3739,(R Z7115 u47 47),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4061 u91 91),Z7417,(R u65 Z27 65)⟩,⟨Z950,(R Z4904 u86 86),Z950,Z950⟩,⟨(R u68 Z1860 68),(R (R (R Z5507 u91 91) u124 124) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u128 (R u120 Z2905 120) 128),(R Z6618 u47 47),(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩⟩,⟨⟨Z242,Z4282,(R Z7542 u46 46),Z242⟩,⟨Z1174,Z5042,Z1174,Z1174⟩,⟨(R u57 Z2093 57),(R (R (R Z5737 u103 103) u112 112) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z6818,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z466,(R (R Z4564 u106 106) u112 112),(R Z7720 u47 47),Z466⟩,⟨Z1394,(R Z5201 u112 112),Z1394,Z1394⟩,⟨(R u77 Z2336 77),(R Z6014 u46 46),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3548,Z6977,Z3548,Z3548⟩⟩,⟨⟨Z710,(R Z4778 u78 78),Z710,Z710⟩,⟨(R u96 Z1643 96),(R Z5339 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2690,Z6358,Z2690,Z2690⟩,⟨Z3794,(R Z7141 u46 46),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z88,(R Z4128 u86 86),Z7442,Z88⟩,⟨(R u4 Z989 4),(R Z4927 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1924,(R (R Z5548 u106 106) u124 124),Z1924,Z1924⟩,⟨(R u121 Z2935 121),(R (R Z6690 u46 46) u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z306,(R Z4338 u91 91),Z7592,Z306⟩,⟨Z1235,(R Z5083 u86 86),Z1235,Z1235⟩,⟨Z2189,(R (R Z5776 u106 106) u124 124),Z2189,Z2189⟩,⟨Z3353,Z6846,Z3353,Z3353⟩⟩,⟨⟨(R Z540 u91 91),(R Z4645 u127 127),(R Z7760 u47 47),(R Z540 u91 91)⟩,⟨(R (R Z1471 u13 13) u61 61),(R Z5232 u124 124),(R (R Z1471 u13 13) u61 61),(R (R Z1471 u13 13) u61 61)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6088 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3606,(R Z7024 u47 47),Z3606,Z3606⟩⟩,⟨⟨(R u77 Z743 77),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u65 Z1698 65),(R Z5389 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2732 53),(R Z6434 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3866,Z7194,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4178 u86 86) u124 124),(R Z7464 u46 46),(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R Z4957 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1967,(R (R Z5585 u124 124) u127 127),Z1967,Z1967⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6733,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u4 Z351 4),Z4390,(R Z7640 u47 47),(R u4 Z351 4)⟩,⟨Z1305,(R (R Z5112 u86 86) u124 124),Z1305,Z1305⟩,⟨Z2233,(R Z5817 u112 112),Z2233,Z2233⟩,⟨Z3422,(R Z6879 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z574 68),(R Z4706 u127 127),(R Z7808 u46 46),(R u68 Z574 68)⟩,⟨(R u62 Z1510 62),(R (R Z5276 u106 106) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2600,Z6174,Z2600,Z2600⟩,⟨Z3675,Z7077,Z3675,Z3675⟩⟩,⟨⟨(R u96 Z790 96),(R Z4843 u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1763 u106 106),(R (R Z5444 u91 91) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6501,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,⟨(R Z3931 u103 103),(R Z7235 u47 47),(R Z3931 u103 103),(R Z3931 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4028 u78 78),(R Z7279 u46 46),(R u1 Z13 1)⟩,⟨(R Z913 u86 86),(R (R Z4880 u78 78) u124 124),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1831 4),(R Z5483 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2891 120),(R Z6556 u46 46),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4251 u127 127),(R Z7509 u47 47),(R u68 Z174 68)⟩,⟨Z1151,(R Z5012 u106 106),Z1151,Z1151⟩,⟨Z2041,(R (R Z5708 u103 103) u106 106),Z2041,Z2041⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6787,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4520 u103 103),(R Z7683 u46 46),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1340,(R Z5166 u86 86),Z1340,Z1340⟩,⟨(R (R Z2292 u106 106) u124 124),Z5970,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3498,Z6941,Z3498,Z3498⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R (R (R Z4758 u78 78) u86 86) u106 106),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨(R u96 Z1581 96),(R (R Z5317 u91 91) u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2661,Z6310,Z2661,Z2661⟩,⟨Z3760,Z7123,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4084 u106 106),Z7423,(R u65 Z31 65)⟩,⟨(R Z967 u91 91),(R (R Z4910 u86 86) u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1865,(R Z5531 u127 127),Z1865,Z1865⟩,⟨(R u57 Z2917 57),(R Z6642 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z254,(R Z4302 u124 124),(R (R Z7561 u46 46) u47 47),Z254⟩,⟨Z1179,(R Z5057 u86 86),Z1179,Z1179⟩,⟨(R u121 Z2123 121),(R (R (R Z5751 u103 103) u124 124) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6824,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4580 u106 106) u124 124),(R Z7728 u46 46),(R Z490 u106 106)⟩,⟨Z1404,(R (R Z5211 u91 91) u103 103),Z1404,Z1404⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),Z6030,(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126)⟩,⟨Z3575,(R Z6989 u47 47),Z3575,Z3575⟩⟩,⟨⟨(R (R Z727 u13 13) u47 47),(R Z4785 u78 78),(R (R Z727 u13 13) u47 47),(R (R Z727 u13 13) u47 47)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5360 u124 124),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u120 Z2698 120),Z6370,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3806,(R Z7159 u46 46),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4134 u86 86),(R Z7449 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),Z4932,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1949 u46 46),(R Z5558 u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2939 121),Z6713,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4346 u91 91),Z7599,(R Z329 u103 103)⟩,⟨(R u121 Z1268 121),(R (R (R Z5091 u86 86) u91 91) u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2213,(R (R (R Z5787 u106 106) u124 124) u127 127),Z2213,Z2213⟩,⟨Z3373,(R Z6853 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4669 u112 112) u127 127),(R Z7778 u46 46),(R Z545 u91 91)⟩,⟨(R u77 Z1479 77),(R Z5257 u127 127),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6118,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3620,(R Z7034 u47 47),Z3620,Z3620⟩⟩,⟨⟨(R u77 Z747 77),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u77 Z747 77),(R u77 Z747 77)⟩,⟨Z1726,(R Z5397 u112 112),Z1726,Z1726⟩,⟨(R u117 Z2738 117),Z6453,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3875,Z7200,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4188 u86 86) u127 127),(R Z7470 u46 46),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),(R Z4961 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1971,(R Z5663 u106 106),Z1971,Z1971⟩,⟨(R u57 Z2955 57),Z6739,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4398,Z7645,(R u68 Z365 68)⟩,⟨Z1316,(R (R Z5135 u86 86) u124 124),Z1316,Z1316⟩,⟨Z2238,Z5823,Z2238,Z2238⟩,⟨Z3428,Z6890,Z3428,Z3428⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4726 u124 124) u127 127),(R Z7824 u47 47),(R u68 Z583 68)⟩,⟨(R u62 Z1520 62),(R Z5285 u112 112),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2608,Z6190,Z2608,Z2608⟩,⟨Z3696,Z7083,Z3696,Z3696⟩⟩,⟨⟨Z833,(R (R (R Z4852 u78 78) u103 103) u112 112),Z833,Z833⟩,⟨Z1771,(R (R Z5455 u91 91) u103 103),Z1771,Z1771⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6518 u46 46),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,⟨(R (R Z3979 u78 78) u86 86),Z7243,(R (R Z3979 u78 78) u86 86),(R (R Z3979 u78 78) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4039 u78 78) u124 124),(R (R Z7287 u46 46) u47 47),(R u1 Z17 1)⟩,⟨Z917,(R (R (R Z4886 u78 78) u112 112) u124 124),Z917,Z917⟩,⟨(R u4 Z1837 4),(R (R Z5489 u91 91) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2897 120),Z6562,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z4266,(R Z7518 u46 46),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1158,(R (R Z5020 u106 106) u127 127),Z1158,Z1158⟩,⟨(R Z2056 u56 56),(R (R Z5718 u103 103) u112 112),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z3075 u64 64),Z6791,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4532 u103 103),(R Z7693 u46 46),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1347,(R (R (R Z5175 u86 86) u112 112) u124 124),Z1347,Z1347⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z5986,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3505,Z6949,Z3505,Z3505⟩⟩,⟨⟨Z664,(R (R Z4762 u78 78) u86 86),Z664,Z664⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5326 u91 91) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2668,Z6326,Z2668,Z2668⟩,⟨Z3764,Z7129,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4111 u124 124),Z7429,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R Z4915 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),(R Z5537 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2922 57),(R Z6662 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4312 u127 127),(R Z7574 u46 46),(R (R Z280 u78 78) u86 86)⟩,⟨(R Z1203 u32 32),(R Z5067 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2138,(R (R Z5758 u106 106) u124 124),Z2138,Z2138⟩,⟨Z3319,Z6834,Z3319,Z3319⟩⟩,⟨⟨Z512,Z4604,(R Z7737 u46 46),Z512⟩,⟨(R Z1419 u32 32),(R Z5216 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),Z6054,(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3587,(R Z6998 u47 47),Z3587,Z3587⟩⟩,⟨⟨(R u77 Z733 77),(R Z4791 u78 78),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5372 u103 103) u127 127),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u53 Z2721 53),Z6394,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3835,(R (R Z7167 u46 46) u47 47),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4150 u86 86) u106 106),Z7454,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),Z4938,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1955,(R Z5567 u112 112),Z1955,Z1955⟩,⟨(R u121 Z2943 121),Z6719,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z334,(R (R Z4359 u91 91) u124 124),(R Z7619 u46 46),Z334⟩,⟨(R u121 Z1280 121),(R (R Z5096 u86 86) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,(R Z5795 u127 127),Z2220,Z2220⟩,⟨Z3382,Z6864,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z554 4),(R Z4682 u124 124),(R Z7787 u46 46),(R u4 Z554 4)⟩,⟨(R u77 Z1487 77),(R (R Z5261 u103 103) u112 112),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6134,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3637,Z7044,Z3637,Z3637⟩⟩,⟨⟨Z762,(R Z4814 u78 78),Z762,Z762⟩,⟨Z1736,(R Z5411 u127 127),Z1736,Z1736⟩,⟨(R u117 Z2744 117),Z6470,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3879,(R Z7212 u47 47),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4196 u91 91),(R Z7476 u47 47),(R u68 Z162 68)⟩,⟨Z1082,(R Z4969 u106 106),Z1082,Z1082⟩,⟨Z1975,(R (R Z5669 u106 106) u124 124),Z1975,Z1975⟩,⟨Z2999,(R Z6745 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z372 68),(R Z4409 u124 124),(R Z7649 u47 47),(R u68 Z372 68)⟩,⟨Z1322,(R (R (R Z5147 u86 86) u103 103) u127 127),Z1322,Z1322⟩,⟨Z2242,(R Z5838 u112 112),Z2242,Z2242⟩,⟨Z3460,Z6902,Z3460,Z3460⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4736 u78 78) u91 91),(R Z7834 u47 47),(R u68 Z590 68)⟩,⟨Z1553,(R Z5291 u127 127),Z1553,Z1553⟩,⟨Z2623,Z6206,Z2623,Z2623⟩,⟨Z3726,Z7096,Z3726,Z3726⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4860 u78 78) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,(R (R (R Z5461 u91 91) u103 103) u124 124),Z1789,Z1789⟩,⟨(R u117 Z2785 117),Z6533,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨(R Z3988 u78 78),Z7248,(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4049 u86 86),(R Z7408 u47 47),(R u65 Z22 65)⟩,⟨Z940,(R (R Z4893 u78 78) u127 127),Z940,Z940⟩,⟨(R u68 Z1853 68),(R (R Z5496 u91 91) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2901 120),(R Z6590 u47 47),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4272 u103 103),(R Z7527 u46 46),(R u65 Z213 65)⟩,⟨Z1166,(R Z5033 u124 124),Z1166,Z1166⟩,⟨Z2083,(R (R Z5724 u103 103) u127 127),Z2083,Z2083⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6809,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z459,(R (R Z4552 u103 103) u127 127),(R Z7702 u47 47),Z459⟩,⟨Z1355,(R (R Z5186 u86 86) u127 127),Z1355,Z1355⟩,⟨(R u77 Z2325 77),Z5998,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨Z3540,(R Z6968 u47 47),Z3540,Z3540⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R (R Z4769 u78 78) u91 91),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨(R u96 Z1638 96),Z5332,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2675,(R Z6338 u47 47),Z2675,Z2675⟩,⟨Z3786,(R Z7134 u47 47),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4120 u127 127),Z7435,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),Z4921,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1905 117),(R Z5543 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2931 121),(R Z6677 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z301,(R (R Z4326 u91 91) u103 103),Z7582,Z301⟩,⟨(R u96 Z1216 96),(R Z5076 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2158 u46 46),(R (R Z5767 u106 106) u127 127),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3337,Z6842,Z3337,Z3337⟩⟩,⟨⟨Z518,Z4625,Z7746,Z518⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5224 u103 103),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),Z6078,(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3595,(R Z7013 u47 47),Z3595,Z3595⟩⟩,⟨⟨Z737,(R (R Z4796 u78 78) u124 124),Z737,Z737⟩,⟨(R u1 Z1668 1),(R (R Z5381 u106 106) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2726 53),Z6410,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3858,Z7190,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4166 u86 86),(R Z7458 u47 47),(R u4 Z146 4)⟩,⟨Z1018,(R Z4951 u127 127),Z1018,Z1018⟩,⟨Z1962,(R Z5574 u124 124),Z1962,Z1962⟩,⟨(R u62 (R u57 Z2947 57) 62),Z6725,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4368 u91 91) u127 127),(R (R Z7627 u46 46) u47 47),(R u4 Z341 4)⟩,⟨Z1294,(R (R Z5104 u86 86) u103 103),Z1294,Z1294⟩,⟨Z2224,(R Z5806 u127 127),Z2224,Z2224⟩,⟨Z3415,(R Z6871 u47 47),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z561 4),(R Z4691 u127 127),(R Z7794 u47 47),(R u4 Z561 4)⟩,⟨Z1506,(R Z5269 u106 106),Z1506,Z1506⟩,⟨Z2581,(R Z6154 u46 46),Z2581,Z2581⟩,⟨Z3644,Z7070,Z3644,Z3644⟩⟩,⟨⟨Z773,(R (R Z4819 u78 78) u112 112),Z773,Z773⟩,⟨Z1750,(R (R Z5424 u91 91) u112 112),Z1750,Z1750⟩,⟨(R u117 Z2750 117),Z6486,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3883,(R Z7223 u46 46),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4214 u106 106),Z7481,(R u68 Z166 68)⟩,⟨Z1093,(R Z4976 u124 124),Z1093,Z1093⟩,⟨Z1990,(R Z5677 u124 124),Z1990,Z1990⟩,⟨(R u57 Z3003 57),Z6759,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4471 u103 103),(R Z7663 u46 46),(R u68 Z379 68)⟩,⟨Z1330,(R (R Z5151 u86 86) u106 106),Z1330,Z1330⟩,⟨Z2254,(R (R (R Z5851 u112 112) u124 124) u127 127),Z2254,Z2254⟩,⟨Z3471,Z6910,Z3471,Z3471⟩⟩,⟨⟨(R u77 Z639 77),(R (R Z4748 u78 78) u124 124),(R (R Z7849 u46 46) u47 47),(R u77 Z639 77)⟩,⟨Z1567,(R (R Z5297 u112 112) u127 127),Z1567,Z1567⟩,⟨Z2639,(R Z6222 u47 47),Z2639,Z2639⟩,⟨Z3732,Z7108,Z3732,Z3732⟩⟩,⟨⟨Z864,(R (R (R Z4865 u78 78) u106 106) u124 124),Z864,Z864⟩,⟨(R Z1813 u103 103),(R (R Z5467 u91 91) u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2819 53),Z6541,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R Z3995 u78 78),Z7259,(R Z3995 u78 78),(R Z3995 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4016 u78 78),Z7273,(R u1 Z10 1)⟩,⟨Z892,(R (R Z4875 u78 78) u127 127),Z892,Z892⟩,⟨(R u4 Z1825 4),(R (R Z5480 u91 91) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6550,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4242 u124 124),Z7501,(R u68 Z171 68)⟩,⟨Z1135,(R (R Z5002 u103 103) u106 106),Z1135,Z1135⟩,⟨Z2032,(R (R Z5692 u112 112) u127 127),Z2032,Z2032⟩,⟨(R u57 Z3014 57),Z6782,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z4512 u127 127),(R Z7678 u46 46),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1337,(R (R Z5162 u86 86) u124 124),Z1337,Z1337⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z5954,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3491,Z6935,Z3491,Z3491⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R Z4754 u78 78) u86 86),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1572,(R (R Z5311 u124 124) u127 127),Z1572,Z1572⟩,⟨Z2658,Z6302,Z2658,Z2658⟩,⟨Z3756,Z7118,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4063 u91 91),Z7418,(R u65 Z28 65)⟩,⟨Z956,(R Z4905 u86 86),Z956,Z956⟩,⟨(R u68 Z1862 68),(R Z5521 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2908 120),Z6630,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z248,Z4290,(R Z7553 u46 46),Z248⟩,⟨Z1176,(R Z5046 u127 127),Z1176,Z1176⟩,⟨(R u57 Z2095 57),(R (R Z5742 u103 103) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z6819,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z469,(R Z4566 u106 106),(R Z7723 u46 46),Z469⟩,⟨Z1396,(R Z5207 u127 127),Z1396,Z1396⟩,⟨Z2342,(R Z6016 u46 46),Z2342,Z2342⟩,⟨Z3550,(R Z6978 u46 46),Z3550,Z3550⟩⟩,⟨⟨Z711,(R (R Z4781 u78 78) u124 124),Z711,Z711⟩,⟨(R u96 Z1644 96),(R Z5352 u103 103),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2692 u56 56),Z6361,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3795,(R Z7142 u47 47),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4129 u86 86) u91 91),Z7444,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),Z4929,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1937,(R (R Z5550 u106 106) u127 127),Z1937,Z1937⟩,⟨(R u121 Z2936 121),(R (R Z6692 u46 46) u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z315,(R (R Z4342 u91 91) u112 112),(R Z7593 u46 46),Z315⟩,⟨(R u57 Z1239 57),(R (R Z5085 u86 86) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,(R (R Z5778 u106 106) u127 127),Z2198,Z2198⟩,⟨Z3355,Z6848,Z3355,Z3355⟩⟩,⟨⟨Z541,(R Z4647 u127 127),(R (R Z7763 u46 46) u47 47),Z541⟩,⟨(R (R Z1472 u13 13) u61 61),(R Z5234 u127 127),(R (R Z1472 u13 13) u61 61),(R (R Z1472 u13 13) u61 61)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6102,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3609,(R Z7027 u46 46),Z3609,Z3609⟩⟩,⟨⟨(R u77 Z744 77),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨Z1706,(R Z5390 u112 112),Z1706,Z1706⟩,⟨(R u53 Z2735 53),(R Z6438 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3868,Z7197,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4180 u86 86) u124 124),(R Z7465 u47 47),(R u4 Z155 4)⟩,⟨(R u53 Z1041 53),(R Z4958 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1968,(R Z5654 u103 103),Z1968,Z1968⟩,⟨(R u62 (R u57 Z2952 57) 62),Z6734,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4394 u112 112),Z7641,(R u4 Z352 4)⟩,⟨Z1310,(R (R Z5114 u86 86) u127 127),Z1310,Z1310⟩,⟨Z2234,(R Z5818 u112 112),Z2234,Z2234⟩,⟨Z3424,(R Z6881 u47 47),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z577 68),(R Z4707 u127 127),(R (R Z7812 u46 46) u47 47),(R u68 Z577 68)⟩,⟨Z1517,(R Z5278 u112 112),Z1517,Z1517⟩,⟨Z2601,Z6178,Z2601,Z2601⟩,⟨Z3684,(R Z7078 u46 46),Z3684,Z3684⟩⟩,⟨⟨(R u96 Z792 96),(R Z4844 u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R Z1764 u106 106),(R Z5449 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2759 53),Z6506,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨(R Z3971 u127 127),Z7238,(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4029 u78 78),(R Z7280 u47 47),(R u1 Z14 1)⟩,⟨Z914,(R (R Z4882 u78 78) u127 127),Z914,Z914⟩,⟨(R u4 Z1833 4),(R (R Z5485 u91 91) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u128 (R u120 Z2893 120) 128),(R Z6557 u47 47),(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨Z175,(R Z4252 u127 127),Z7510,Z175⟩,⟨Z1153,(R Z5013 u106 106),Z1153,Z1153⟩,⟨Z2045,(R (R (R Z5710 u103 103) u106 106) u112 112),Z2045,Z2045⟩,⟨Z3072,Z6788,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z427 65),(R Z4523 u103 103),(R Z7685 u47 47),(R u65 Z427 65)⟩,⟨Z1342,(R (R Z5171 u86 86) u127 127),Z1342,Z1342⟩,⟨(R (R Z2293 u112 112) u124 124),Z5974,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3500,(R Z6942 u46 46),Z3500,Z3500⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R (R Z4759 u78 78) u86 86),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨(R u96 Z1582 96),(R Z5319 u91 91),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2662,Z6314,Z2662,Z2662⟩,⟨Z3761,(R Z7124 u46 46),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4100,Z7424,(R u65 Z32 65)⟩,⟨(R Z968 u91 91),(R (R Z4911 u86 86) u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1871,(R (R Z5532 u103 103) u106 106),Z1871,Z1871⟩,⟨(R u57 Z2918 57),Z6646,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4309 u127 127),(R Z7562 u46 46),(R (R Z275 u78 78) u86 86)⟩,⟨Z1180,(R (R Z5058 u86 86) u91 91),Z1180,Z1180⟩,⟨(R u121 Z2125 121),(R (R Z5754 u106 106) u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6825 u46 46),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4586 u106 106) u127 127),(R Z7730 u47 47),(R (R Z491 u78 78) u106 106)⟩,⟨Z1409,(R (R Z5212 u91 91) u106 106),Z1409,Z1409⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6042,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3583,Z6992,Z3583,Z3583⟩⟩,⟨⟨(R (R Z729 u13 13) u47 47),(R Z4787 u78 78),(R (R Z729 u13 13) u47 47),(R (R Z729 u13 13) u47 47)⟩,⟨(R u96 Z1649 96),(R Z5362 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u120 Z2699 120),Z6382,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3823,(R Z7160 u47 47),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4136 u86 86),(R Z7450 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4934 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1951,(R Z5559 u112 112),Z1951,Z1951⟩,⟨(R u121 Z2940 121),Z6716,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4347 u91 91),(R Z7601 u46 46),(R Z330 u103 103)⟩,⟨(R u121 Z1270 121),(R (R (R Z5092 u86 86) u91 91) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2214 u47 47),(R Z5789 u112 112),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3375,Z6854,Z3375,Z3375⟩⟩,⟨⟨Z546,(R (R Z4670 u112 112) u127 127),(R Z7779 u47 47),Z546⟩,⟨(R u77 Z1481 77),(R (R Z5258 u103 103) u106 106),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6126,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3632,Z7038,Z3632,Z3632⟩⟩,⟨⟨Z749,(R (R Z4807 u78 78) u91 91),Z749,Z749⟩,⟨Z1729,(R (R Z5400 u112 112) u124 124),Z1729,Z1729⟩,⟨(R u117 Z2740 117),Z6454,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3876,Z7203,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4190,(R Z7471 u47 47),(R u68 Z159 68)⟩,⟨(R u117 Z1067 117),(R (R Z4963 u91 91) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1972,(R (R Z5665 u106 106) u112 112),Z1972,Z1972⟩,⟨(R u57 Z2956 57),Z6740,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4399,Z7646,(R u68 Z366 68)⟩,⟨Z1317,(R (R Z5137 u86 86) u127 127),Z1317,Z1317⟩,⟨Z2239,(R Z5827 u127 127),Z2239,Z2239⟩,⟨Z3430,Z6896,Z3430,Z3430⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4727 u124 124) u127 127),Z7825,(R u68 Z586 68)⟩,⟨(R Z1521 u32 32),Z5286,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2609,Z6193,Z2609,Z2609⟩,⟨Z3707,Z7086,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4853 u78 78) u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1782,Z1782⟩,⟨(R u53 Z2763 53),(R Z6520 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R Z3985 u78 78),(R Z7244 u46 46),(R Z3985 u78 78),(R Z3985 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4040 u78 78) u124 124),(R Z7290 u47 47),(R u1 Z18 1)⟩,⟨Z926,(R (R (R Z4888 u78 78) u112 112) u127 127),Z926,Z926⟩,⟨(R u4 Z1838 4),(R (R (R Z5491 u91 91) u112 112) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2898 120),Z6578,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4269 u103 103),(R Z7519 u47 47),(R u65 Z207 65)⟩,⟨Z1160,(R Z5022 u112 112),Z1160,Z1160⟩,⟨(R u120 Z2068 120),(R Z5719 u103 103),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z3077 u64 64),Z6798,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z440,(R (R Z4542 u103 103) u124 124),(R Z7694 u47 47),Z440⟩,⟨Z1348,(R (R (R Z5177 u86 86) u112 112) u127 127),Z1348,Z1348⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61),Z5989,(R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61),(R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61)⟩,⟨Z3530,Z6950,Z3530,Z3530⟩⟩,⟨⟨Z666,(R (R Z4763 u78 78) u86 86),Z666,Z666⟩,⟨(R u96 Z1635 96),(R Z5329 u103 103),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2669,Z6330,Z2669,Z2669⟩,⟨Z3778,Z7131,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4112 u124 124),(R Z7430 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R Z4916 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1887 53),(R (R Z5539 u103 103) u124 124),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u57 Z2928 57),Z6666,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z281,(R Z4314 u91 91),(R Z7575 u47 47),Z281⟩,⟨(R Z1205 u56 56),(R (R Z5072 u86 86) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2140,(R (R Z5760 u106 106) u127 127),Z2140,Z2140⟩,⟨Z3321,(R Z6835 u46 46),Z3321,Z3321⟩⟩,⟨⟨Z514,(R Z4609 u124 124),(R Z7738 u47 47),Z514⟩,⟨(R Z1420 u32 32),(R Z5217 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2449 u103 103) u112 112),Z6058,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3589,(R Z7005 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R u77 Z734 77),(R (R Z4792 u78 78) u112 112),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u96 Z1653 96),(R Z5374 u106 106),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u53 Z2722 53),Z6402,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3837,(R Z7168 u46 46),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4158 u86 86),Z7455,(R u4 Z143 4)⟩,⟨(R u68 Z1013 68),(R Z4941 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1957,(R (R Z5569 u112 112) u124 124),Z1957,Z1957⟩,⟨(R u121 Z2944 121),Z6720,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4365 u91 91) u127 127),(R Z7620 u47 47),(R u4 Z335 4)⟩,⟨(R Z1282 u91 91),(R (R (R Z5099 u86 86) u91 91) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2221,(R Z5797 u112 112),Z2221,Z2221⟩,⟨Z3385,(R Z6865 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z555 4),(R Z4683 u124 124),(R Z7788 u47 47),(R u4 Z555 4)⟩,⟨(R u77 Z1490 77),(R Z5263 u103 103),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6142,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3639,Z7048,Z3639,Z3639⟩⟩,⟨⟨Z765,(R (R Z4815 u78 78) u103 103),Z765,Z765⟩,⟨Z1738,(R (R Z5416 u124 124) u127 127),Z1738,Z1738⟩,⟨(R u117 Z2745 117),Z6473,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3880,Z7217,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4198,Z7477,(R u68 Z163 68)⟩,⟨Z1087,Z4971,Z1087,Z1087⟩,⟨Z1976,(R (R Z5671 u106 106) u127 127),Z1976,Z1976⟩,⟨(R u57 Z3000 57),Z6746,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4418 u127 127),Z7650,(R u68 Z373 68)⟩,⟨Z1326,(R (R Z5148 u86 86) u106 106),Z1326,Z1326⟩,⟨Z2243,(R (R Z5842 u112 112) u127 127),Z2243,Z2243⟩,⟨Z3465,Z6904,Z3465,Z3465⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4740 u78 78) u103 103),(R (R Z7837 u46 46) u47 47),(R u68 Z592 68)⟩,⟨Z1564,(R Z5292 u112 112),Z1564,Z1564⟩,⟨Z2634,Z6210,Z2634,Z2634⟩,⟨Z3727,Z7098,Z3727,Z3727⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,(R (R (R Z5463 u91 91) u103 103) u127 127),Z1790,Z1790⟩,⟨Z2806,Z6534,Z2806,Z2806⟩,⟨(R (R Z3989 u78 78) u91 91),Z7252,(R (R Z3989 u78 78) u91 91),(R (R Z3989 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4051 u86 86),Z7411,(R u65 Z23 65)⟩,⟨Z941,(R (R Z4895 u78 78) u124 124),Z941,Z941⟩,⟨(R u68 Z1854 68),(R (R Z5498 u91 91) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u128 (R u120 Z2902 120) 128),Z6594,(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4274 u106 106),(R Z7535 u46 46),(R u65 Z214 65)⟩,⟨Z1167,(R Z5035 u127 127),Z1167,Z1167⟩,⟨(R u57 Z2086 57),(R (R Z5729 u103 103) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z6813,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z461,(R Z4556 u106 106),(R Z7708 u46 46),Z461⟩,⟨Z1358,(R (R (R Z5191 u86 86) u124 124) u127 127),Z1358,Z1358⟩,⟨(R u77 Z2328 77),Z6002,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3545,Z6972,Z3545,Z3545⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R (R Z4773 u78 78) u103 103),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5333 u112 112),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2680,Z6342,Z2680,Z2680⟩,⟨Z3787,Z7135,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4122 u86 86),Z7439,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R Z4922 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),(R (R Z5544 u106 106) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2932 121),(R Z6678 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z302,(R (R Z4327 u91 91) u103 103),(R Z7584 u46 46),Z302⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R Z5077 u86 86) u103 103),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R Z2159 u46 46),(R (R Z5768 u106 106) u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3341,Z6843,Z3341,Z3341⟩⟩,⟨⟨Z523,Z4627,(R Z7755 u46 46),Z523⟩,⟨Z1447,(R Z5225 u106 106),Z1447,Z1447⟩,⟨Z2472,Z6082,Z2472,Z2472⟩,⟨Z3596,Z7014,Z3596,Z3596⟩⟩,⟨⟨Z738,(R (R Z4798 u78 78) u127 127),Z738,Z738⟩,⟨(R u65 Z1689 65),Z5382,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2728 53),Z6414,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3859,Z7191,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4167 u86 86),Z7459,(R u4 Z150 4)⟩,⟨Z1023,(R Z4952 u91 91),Z1023,Z1023⟩,⟨Z1963,(R Z5576 u127 127),Z1963,Z1963⟩,⟨(R u57 Z2948 57),Z6726,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4378 u103 103),(R Z7630 u47 47),(R u4 Z345 4)⟩,⟨Z1299,(R Z5106 u86 86),Z1299,Z1299⟩,⟨Z2225,(R Z5808 u124 124),Z2225,Z2225⟩,⟨Z3417,(R Z6874 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z563 4),(R Z4692 u127 127),Z7798,(R u4 Z563 4)⟩,⟨(R u62 Z1507 62),(R (R Z5270 u106 106) u112 112),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2582,(R Z6156 u46 46),Z2582,Z2582⟩,⟨Z3649,Z7071,Z3649,Z3649⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4823 u78 78) u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1760 u106 106),(R Z5425 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2751 117),Z6493,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3884,(R Z7224 u47 47),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4216 u106 106),(R (R Z7483 u46 46) u47 47),(R u68 Z167 68)⟩,⟨Z1098,(R Z4978 u127 127),Z1098,Z1098⟩,⟨(R Z1999 u47 47),(R Z5679 u127 127),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u57 Z3010 57),(R Z6760 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z384,(R Z4472 u103 103),(R Z7664 u47 47),Z384⟩,⟨Z1331,(R (R (R Z5154 u86 86) u106 106) u124 124),Z1331,Z1331⟩,⟨Z2259,(R Z5856 u127 127),Z2259,Z2259⟩,⟨Z3472,(R Z6913 u46 46),Z3472,Z3472⟩⟩,⟨⟨(R u77 Z640 77),(R (R Z4750 u78 78) u127 127),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨Z1568,Z5298,Z1568,Z1568⟩,⟨Z2645,(R Z6224 u47 47),Z2645,Z2645⟩,⟨Z3733,Z7109,Z3733,Z3733⟩⟩,⟨⟨Z879,(R (R (R Z4867 u78 78) u106 106) u127 127),Z879,Z879⟩,⟨(R Z1814 u103 103),(R (R (R Z5470 u91 91) u106 106) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2820 53),Z6542,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨(R Z3996 u78 78),(R Z7261 u46 46),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30737 ok30737)
