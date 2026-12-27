import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s16682 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7517028442) (lf 90117) (lf 90117)) (lf 26941055131685) (lf 114912656949392) (lf 3391845)) (node (node (lf 1155085) (lf 990888684977258516) (lf 1155085) (lf 1155085)) (lf 93089501971846011145191444) (lf 107598678076773038304280612) (lf 7516930055)) (node (node (lf 711652314142883974) (lf 936853186835775550) (lf 711652314142883974) (lf 711652314142883974)) (lf 138551150149804) (lf 8389566549) (lf 94564443177004)) (node (node (lf 10805821592) (lf 1153040264614051902) (lf 10805821592) (lf 10805821592)) (lf 15638012103) (lf 3293463) (lf 954865382027067450))) (node (node (node (lf 1597579) (lf 792721504743063564) (lf 1597579) (lf 1597579)) (lf 103915728511117) (lf 120960574849172) (lf 3359091)) (node (node (lf 81605370723245044590043142) (lf 6936768487716607623190) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (lf 11437260579666835947558) (lf 893027) (lf 98964502642716)) (node (node (lf 12416458905) (lf 7010609514903689986084) (lf 12416458905) (lf 12416458905)) (lf 12819316910) (lf 1040507) (lf 837765196658720814)) (node (lf 99517413531813) (lf 44535388872717) (lf 3359031) (lf 112156226535500))) (node (node (node (lf 581639) (lf 1153024868095590412) (lf 581639) (lf 581639)) (lf 105015240155303) (lf 12765696388194831515674) (lf 3383707)) (node (node (lf 11879456911) (lf 140748227035162) (lf 11879456911) (lf 11879456911)) (lf 105015911211163) (lf 8389533805) (lf 86869874753566)) (node (node (lf 15944730714125) (lf 7969840213335401267248) (lf 15944730714125) (lf 15944730714125)) (lf 13624729795) (lf 1720444884832075838) (lf 98962489393204)) (node (lf 3825541159) (lf 8117504253868195217548) (lf 3473729) (lf 113258154115150))) (node (node (node (lf 1646745) (lf 6936768483318561112078) (lf 1646745) (lf 1646745)) (lf 3288703017) (lf 6107619407) (lf 86870479323166)) (node (node (lf 46731190542357) (lf 855780696961564720) (lf 46731190542357) (lf 46731190542357)) (lf 4094074909) (lf 7584210991) (lf 783720899202629676)) (node (node (lf 88521357615255) (lf 1153049059767681072) (lf 88521357615255) (lf 88521357615255)) (lf 927851487757353094) (lf 3244301) (lf 6443155510)) (node (lf 15637815465) (lf 936862535504150670) (lf 3424597) (lf 125351037239382)))) (node (node (node (node (lf 286731) (lf 125352782102624) (lf 286731) (lf 286731)) (lf 33538124849165) (lf 5839151171) (lf 3457383)) (node (node (lf 81000833945388945089052676) (lf 140752253517844) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 103916265447573) (lf 129757943210180) (lf 9060728922)) (node (node (lf 3825410071) (lf 120959567921222) (lf 3825410071) (lf 3825410071)) (lf 4228341791) (lf 7852433461) (lf 94565516967980)) (node (node (lf 2617548835) (lf 8560262135479863541828) (lf 2617548835) (lf 2617548835)) (lf 14564335817) (lf 3490077) (lf 102263037804602))) (node (node (node (lf 7158066364012550996100) (lf 936836692819181580) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8707709976289488486564) (lf 48934106488855) (lf 3252619)) (node (node (lf 6420178585566483398790) (lf 1153025968278323222) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 31339772813353) (lf 909387) (lf 6040502300)) (node (node (lf 32437673631771) (lf 1153018272770555942) (lf 32437673631771) (lf 32437673631771)) (lf 4228358193) (lf 14020088513050675347516) (lf 95663954772014)) (node (lf 8412526037914533249156) (lf 12249124496039062568972) (lf 3277113) (lf 112157031874636))) (node (node (node (lf 1630343) (lf 720658413281001486) (lf 1630343) (lf 1630343)) (lf 131404458746023) (lf 16913244364) (lf 3539327)) (node (node (lf 14026940557) (lf 1153035864151556122) (lf 14026940557) (lf 14026940557)) (lf 103366643761306) (lf 7315693613) (lf 927828390697353246)) (node (node (lf 1279038238836817932) (lf 7231979457584931782704) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 97926681115943860034904068) (lf 3227907) (lf 98964502921268)) (node (lf 7046766629) (lf 8707854109071898083468) (lf 3195205) (lf 116554675699796))) (node (node (node (lf 1812045835) (lf 1153030365788028942) (lf 1812045835) (lf 1812045835)) (lf 97318524526737) (lf 6107553823) (lf 95666572230702)) (node (node (lf 83418980840614172431630340) (lf 140749300826160) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 8389107741) (lf 8523735119) (lf 810742499382820908)) (node (node (lf 105014166282383) (lf 140752253812792) (lf 105014166282383) (lf 105014166282383)) (lf 5436416071) (lf 3244303) (lf 7516930102)) (node (lf 3959808043) (lf 1712209) (lf 3227993) (lf 8456503382)))) (node (node (node (node (lf 1138821) (lf 138546921832544) (lf 1138821) (lf 1138821)) (lf 90673421238057828838834188) (lf 12544308434414017740820) (lf 3457387)) (node (node (lf 918813498284261508) (lf 828750302433181718) (lf 918813498284261508) (lf 918813498284261508)) (lf 103366442524836) (lf 57731273252903) (lf 94564442800156)) (node (node (lf 5973155865) (lf 140751448309840) (lf 5973155865) (lf 5973155865)) (lf 8523341879) (lf 1908953) (lf 1135001672419770412)) (node (node (lf 11476983971) (lf 140752254009424) (lf 11476983971) (lf 11476983971)) (lf 6107537483) (lf 3227943) (lf 1026922976333529146))) (node (node (node (lf 565253) (lf 1153011673955860492) (lf 565253) (lf 565253)) (lf 8707709976289488437388) (lf 53332287332425) (lf 3375485)) (node (node (lf 1140973581) (lf 792721505682587674) (lf 1140973581) (lf 1140973581)) (lf 12416622745) (lf 1958125) (lf 8456454172)) (node (node (lf 50031738724379) (lf 1153035864956862502) (lf 50031738724379) (lf 50031738724379)) (lf 175926021685304) (lf 141304224653533) (lf 95663954804782)) (node (lf 88858040197222780681601030) (lf 121510062301381) (lf 3440955) (lf 1135019264605814860))) (node (node (node (lf 1187975) (lf 720660612304289806) (lf 1187975) (lf 1187975)) (lf 8781505959783715651726) (lf 8523620443) (lf 774706006386376734)) (node (node (lf 1204243) (lf 140748495519780) (lf 1204243) (lf 1204243)) (lf 4094124077) (lf 15906676941) (lf 86867459096606)) (node (node (lf 17044242358287) (lf 990899681972748336) (lf 17044242358287) (lf 17044242358287)) (lf 7822338331541218279556) (lf 3383707) (lf 98964503003188)) (node (lf 11342766245) (lf 5436465167) (lf 3162439) (lf 116556688998484))) (node (node (node (lf 10403029131) (lf 792721505279934484) (lf 10403029131) (lf 10403029131)) (lf 97318457409680) (lf 8523472927) (lf 113258758062158)) (node (node (lf 954862087049461892) (lf 120958628397112) (lf 954862087049461892) (lf 954862087049461892)) (lf 68723570745373) (lf 13577312605488510992464) (lf 9297996777246626889772)) (node (node (lf 7010483411371519295630) (lf 1153029269363392572) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 5973286981) (lf 3195157) (lf 138546921832502)) (node (lf 12550774955) (lf 62128917192781) (lf 3440987) (lf 8456634454)))) (node (node (node (node (lf 1204359) (lf 140749300326448) (lf 1204359) (lf 1204359)) (lf 95119232770189) (lf 121510330671253) (lf 3408241)) (node (node (lf 43432789811215) (lf 972865490509299734) (lf 43432789811215) (lf 43432789811215)) (lf 34638441930791) (lf 62129454243941) (lf 95663954444316)) (node (node (lf 14563877015) (lf 140753058922600) (lf 14563877015) (lf 14563877015)) (lf 34638576148527) (lf 17248886969) (lf 95663954509870)) (node (lf 88255274414891845003001860) (lf 13893198019) (lf 3522861) (lf 9298185936127558189114))) (node (node (node (lf 1613957) (lf 1153018271025725452) (lf 1613957) (lf 1613957)) (lf 34637904994319) (lf 12691792317210304249880) (lf 3473789)) (node (node (lf 5435957261) (lf 936836693758705690) (lf 5435957261) (lf 5435957261)) (lf 94905178124558541550665754) (lf 1958059) (lf 6862963501421172195358)) (node (node (lf 86871821664394) (lf 7010609521500759752752) (lf 86871821664394) (lf 86871821664394)) (lf 1597507) (lf 140754468831452) (lf 95665028595758)) (node (lf 95668787273862) (lf 121510062301325) (lf 3350935) (lf 113257214558286))) (node (node (node (lf 1253521) (lf 972865489972428814) (lf 1253521) (lf 1253521)) (lf 26941189365801) (lf 6510272543) (lf 86870478995486)) (node (node (lf 10134659219) (lf 120957420437542) (lf 10134659219) (lf 10134659219)) (lf 68723570860085) (lf 15906480301) (lf 86868935524382)) (node (node (lf 34636696838159) (lf 1153035865627951152) (lf 34636696838159) (lf 34636696838159)) (lf 98530627489893313900199942) (lf 3260681) (lf 1135009369000722486)) (node (lf 11879653541) (lf 131405666967751) (lf 3457357) (lf 6845841494))) (node (node (node (lf 13624270987) (lf 972865490375082004) (lf 13624270987) (lf 13624270987)) (lf 3959857203) (lf 843875) (lf 8926511190)) (node (node (lf 84022336846697872777953286) (lf 936852087324147772) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 139100905971885) (lf 811059) (lf 1026915279752052780)) (node (node (lf 855771900802154638) (lf 1153040264479834172) (lf 855771900802154638) (lf 855771900802154638)) (lf 7047159881) (lf 3162391) (lf 918836586081779770)) (node (lf 11745452171) (lf 114912791199944) (lf 3318163) (lf 7516979290))))) (node (node (node (node (node (lf 90119) (lf 8456552538) (lf 90119) (lf 90119)) (lf 33538393350181) (lf 5839167571) (lf 3424613)) (node (node (lf 24740957921293) (lf 1153018271562596372) (lf 24740957921293) (lf 24740957921293)) (lf 93091568025198314593337380) (lf 107598678076771388835266596) (lf 8456454149)) (node (node (lf 83573018345606) (lf 972881983854805054) (lf 83573018345606) (lf 83573018345606)) (lf 1564735) (lf 8389566517) (lf 94565516918828)) (node (node (lf 10805821584) (lf 140752253861950) (lf 10805821584) (lf 10805821584)) (lf 14027399365) (lf 3326231) (lf 954865383100809274))) (node (node (node (lf 1335443) (lf 828750301762093068) (lf 1335443) (lf 1335443)) (lf 130304007577741) (lf 5973401683) (lf 3391859)) (node (node (lf 113810124972175) (lf 1153018271696814102) (lf 113810124972175) (lf 113810124972175)) (lf 11437260579666835947542) (lf 893003) (lf 1135009369000722460)) (node (node (lf 14563942553) (lf 1153024869706203172) (lf 14563942553) (lf 14563942553)) (lf 12819316894) (lf 1007707) (lf 927837186521940014)) (node (lf 125906229502117) (lf 12249124497688531386436) (lf 3424567) (lf 112156629188684))) (node (node (node (lf 1171591) (lf 1153035863212032012) (lf 1171591) (lf 1171591)) (lf 131403519221927) (lf 139103053717709) (lf 3408255)) (node (node (lf 14026940559) (lf 6936768489915630878746) (lf 14026940559) (lf 14026940559)) (lf 104466222637226) (lf 7584194637) (lf 837756398552432670)) (node (node (lf 33537051025429) (lf 990895283926171696) (lf 33537051025429) (lf 33537051025429)) (lf 1613893) (lf 2105596) (lf 837768493180338228)) (node (lf 7046766631) (lf 8707800064226900869260) (lf 3522881) (lf 113258154164302))) (node (node (node (lf 1646761) (lf 1153018271159943182) (lf 1646761) (lf 1646761)) (lf 3288702993) (lf 8523571287) (lf 783720902222528556)) (node (node (lf 46732801187861) (lf 936845490254381104) (lf 46732801187861) (lf 46732801187861)) (lf 8389107765) (lf 8523735143) (lf 783720899605282860)) (node (node (lf 88521357615247) (lf 1153024871048380472) (lf 88521357615247) (lf 88521357615247)) (lf 109964519030918) (lf 3260685) (lf 138546787303478)) (node (lf 15637881001) (lf 1071971074416656526) (lf 3490133) (lf 6845890646)))) (node (node (node (node (lf 548875) (lf 7517028448) (lf 548875) (lf 548875)) (lf 90671650296583557193433100) (lf 1744981) (lf 3309929)) (node (node (lf 81000834017446539126980612) (lf 1153049057888632852) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 101716973625493) (lf 129757943210148) (lf 8926511200)) (node (node (lf 5972893719) (lf 140750777221190) (lf 5972893719) (lf 5972893719)) (lf 8523341883) (lf 2105577) (lf 1135001672419639340)) (node (node (lf 2885984291) (lf 140752253911108) (lf 2885984291) (lf 2885984291)) (lf 15638077641) (lf 3178789) (lf 102261024571450))) (node (node (node (lf 106501) (lf 972865489838211084) (lf 106501) (lf 106501)) (lf 8707655931444491223180) (lf 5839052823) (lf 3449251)) (node (node (lf 7600770206283894702214) (lf 1153035863883120662) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 3825655833) (lf 909355) (lf 6443155484)) (node (node (lf 50029859676187) (lf 1153022670817132582) (lf 50029859676187) (lf 50029859676187)) (lf 4228325425) (lf 1711436586065756220) (lf 95665028513838)) (node (lf 8412526040113757855876) (lf 12249124497688531337228) (lf 3309881) (lf 112157702963276))) (node (node (node (lf 598033) (lf 6124994650483552600078) (lf 598033) (lf 598033)) (lf 131404458745999) (lf 138553297895628) (lf 9060401180)) (node (node (lf 11879587985) (lf 1153049058291286042) (lf 11879587985) (lf 11879587985)) (lf 104466155389082) (lf 8389500973) (lf 927828391100006430)) (node (node (lf 1279055281468424212) (lf 990896383437815856) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 125907840311491) (lf 3416479) (lf 98962489688116)) (node (lf 3825606697) (lf 1695823) (lf 3227973) (lf 116556688965716))) (node (node (node (lf 1812062219) (lf 1153035863346249742) (lf 1812062219) (lf 1812062219)) (lf 797232803100295312) (lf 8523571231) (lf 102263641866298)) (node (node (lf 117110136283283) (lf 846777895753318456) (lf 117110136283283) (lf 117110136283283)) (lf 33538661785629) (lf 8523735087) (lf 837764094731173932)) (node (node (lf 87421577519247) (lf 7231979464182001549372) (lf 87421577519247) (lf 87421577519247)) (lf 5973286983) (lf 3260687) (lf 138546787336246)) (node (lf 3959775267) (lf 53331750412365) (lf 3277145) (lf 125352782102614)))) (node (node (node (node (lf 1204357) (lf 8456634470) (lf 1204357) (lf 1204357)) (lf 90673421238059478307602444) (lf 121510599237829) (lf 3539307)) (node (node (lf 918828891447050372) (lf 846764700942696470) (lf 918828891447050372) (lf 918828891447050372)) (lf 103366442524820) (lf 13208364209916567371846) (lf 94565516541980)) (node (node (lf 10268893333) (lf 120960775880792) (lf 10268893333) (lf 10268893333)) (lf 4228243487) (lf 1908921) (lf 94566456623148)) (node (node (lf 1351717) (lf 140752254074968) (lf 1351717) (lf 1351717)) (lf 13893214411) (lf 3260711) (lf 102262098362426))) (node (node (node (lf 1155205) (lf 6936768482219049484300) (lf 1155205) (lf 1155205)) (lf 1433647) (lf 103971162662587912732344344) (lf 3391869)) (node (node (lf 3288473615) (lf 828750302701617178) (lf 3288473615) (lf 3288473615)) (lf 101716906541208) (lf 1941707) (lf 138546787385372)) (node (node (lf 85232590831888008332066826) (lf 140752253665318) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 175926021685296) (lf 141304224653501) (lf 95665028546606)) (node (lf 96218610196643) (lf 130306155323589) (lf 3473723) (lf 112158642667596))) (node (node (node (lf 1253511) (lf 7010456380421731205134) (lf 1253511) (lf 1253511)) (lf 8781505959783715618958) (lf 6510305311) (lf 783713205641134110)) (node (node (lf 1543675923) (lf 828753601639153702) (lf 1543675923) (lf 1543675923)) (lf 4094124061) (lf 15906676909) (lf 86867861749790)) (node (node (lf 2080595991) (lf 1153029268558086192) (lf 2080595991) (lf 2080595991)) (lf 8412634141899923931268) (lf 3178761) (lf 1135006070600597556)) (node (lf 11879653543) (lf 5302181903) (lf 3211591) (lf 116556689047636))) (node (node (node (lf 11476770955) (lf 846764700808478740) (lf 11476770955) (lf 11476770955)) (lf 97318457376912) (lf 6510288977) (lf 113258758389838)) (node (node (lf 954862087250813060) (lf 1044936279357980728) (lf 954862087250813060) (lf 954862087250813060)) (lf 103916399665325) (lf 13577312605488510992432) (lf 837764097147093036)) (node (node (lf 720663361889681550) (lf 1153030368875036732) (lf 720663361889681550) (lf 720663361889681550)) (lf 7047028805) (lf 3227925) (lf 7600977394952135344186)) (node (lf 11611234443) (lf 101553310987325458780586000) (lf 3473755) (lf 138546921832534)))) (node (node (node (node (lf 1335431) (lf 17181671523) (lf 1335431) (lf 1335431)) (lf 103915728511141) (lf 990910679573102740) (lf 3457393)) (node (node (lf 81604190059559036492267526) (lf 120957017702422) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 34638441930775) (lf 13282160193960214593576) (lf 95665967710236)) (node (node (lf 10805780629) (lf 6936768495413189017636) (lf 10805780629) (lf 10805780629)) (lf 69823216705591) (lf 15638143161) (lf 95665967775790)) (node (lf 99517413499043) (lf 13893197963) (lf 3457327) (lf 102263038017594))) (node (node (node (lf 122887) (lf 7010609501709550452748) (lf 122887) (lf 122887)) (lf 34637770711055) (lf 14564368585) (lf 3506557)) (node (node (lf 5436219409) (lf 972865490777735194) (lf 5436219409) (lf 5436219409)) (lf 94905178124558541550600218) (lf 1663147) (lf 774706003366477854)) (node (node (lf 102265185853586) (lf 7231970450385677025328) (lf 102265185853586) (lf 102265185853586)) (lf 4765294659) (lf 140754468831420) (lf 95665968119854)) (node (lf 1384489) (lf 130306155323533) (lf 3375425) (lf 113258154082382))) (node (node (node (lf 1384593) (lf 120957017636878) (lf 1384593) (lf 1384593)) (lf 3288719405) (lf 8523620431) (lf 86870479208478)) (node (node (lf 10403094675) (lf 1044926383753330726) (lf 10403094675) (lf 10403094675)) (lf 33539064438813) (lf 1957999) (lf 86869875048478)) (node (node (lf 2080563215) (lf 990910677089189936) (lf 2080563215) (lf 2080563215)) (lf 98531217821732469624815622) (lf 3293449) (lf 102263037575222)) (node (lf 12416524453) (lf 114912858267791) (lf 3178833) (lf 7516930134))) (node (node (node (lf 11476885643) (lf 120957017686036) (lf 11476885643) (lf 11476885643)) (lf 3959873587) (lf 1876069) (lf 9060728918)) (node (node (lf 84023517438318590189256710) (lf 972880884343177276) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103916332548268) (lf 679987) (lf 94565516886060)) (node (node (lf 855771350710796430) (lf 140752253845564) (lf 855771350710796430) (lf 855771350710796430)) (lf 13490512069) (lf 3211543) (lf 918836587021303866)) (node (lf 12550758563) (lf 941365585509941392) (lf 3440993) (lf 138546787385434))))) (node (node (node (node (node (lf 548871) (lf 8456634458) (lf 548871) (lf 548871)) (lf 26941055082509) (lf 6107603027) (lf 3457381)) (node (node (lf 42334217805837) (lf 1153024868632461332) (lf 42334217805837) (lf 42334217805837)) (lf 93091568025198314593337364) (lf 130307766132933) (lf 8926511194)) (node (node (lf 86871620378758) (lf 140750240350270) (lf 86871620378758) (lf 86871620378758)) (lf 4228341815) (lf 7852564565) (lf 94566456442924)) (node (node (lf 88521290481808) (lf 7969930296323065118788) (lf 88521290481808) (lf 88521290481808)) (lf 14564270277) (lf 3277083) (lf 102260621885498))) (node (node (node (lf 1597587) (lf 846764700271607820) (lf 1597587) (lf 1597587)) (lf 103915460010125) (lf 5973401671) (lf 3424627)) (node (node (lf 113811198697611) (lf 1153022669743390742) (lf 113811198697611) (lf 113811198697611)) (lf 1515577) (lf 892971) (lf 102263037575196)) (node (node (lf 14564139161) (lf 1153025969217847332) (lf 14564139161) (lf 14564139161)) (lf 12819218590) (lf 1007675) (lf 927837189206294574)) (node (lf 6641602578041397330052) (lf 12248998395249496195084) (lf 3473719) (lf 112158642454604))) (node (node (node (lf 1237127) (lf 140752253452300) (lf 1237127) (lf 1237127)) (lf 105015240155279) (lf 14832795852) (lf 3441023)) (node (node (lf 10805715085) (lf 1153018271965249562) (lf 10805715085) (lf 10805715085)) (lf 104466222637210) (lf 7584194605) (lf 837756399626174494)) (node (node (lf 33537051025421) (lf 8560136023695180660784) (lf 33537051025421) (lf 33537051025421)) (lf 97926090784102505085681668) (lf 3162371) (lf 98962087002164)) (node (lf 3288670245) (lf 8707854109071898132620) (lf 3547567) (lf 113258154295374))) (node (node (node (lf 7379454317793767374980) (lf 1153024868229808142) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 7583703085) (lf 6107619359) (lf 95666571755566)) (node (node (lf 83417800140907063963435012) (lf 972874287273410608) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4094009373) (lf 7449927759) (lf 9297942734051098345516)) (node (node (lf 105014166282395) (lf 1153025970560024632) (lf 105014166282395) (lf 105014166282395)) (lf 1646665) (lf 3162383) (lf 8456421430)) (node (lf 3154485291) (lf 1071971074416623758) (lf 3178841) (lf 7516979286)))) (node (node (node (node (lf 286739) (lf 8456552544) (lf 286739) (lf 286739)) (lf 90673421238059478307651620) (lf 48933972254741) (lf 3359083)) (node (node (lf 112711552868493) (lf 720660612841160726) (lf 112711552868493) (lf 112711552868493)) (lf 103915996881045) (lf 127558718357668) (lf 9060728928)) (node (node (lf 3825410069) (lf 972891879459455056) (lf 3825410069) (lf 3825410069)) (lf 4228309039) (lf 2105561) (lf 94566456492076)) (node (node (lf 11208532131) (lf 1153049061109858372) (lf 11208532131) (lf 11208532131)) (lf 15638143177) (lf 3195173) (lf 102262098313274))) (node (node (node (lf 172037) (lf 120957017620492) (lf 172037) (lf 172037)) (lf 8707709976289488486540) (lf 1777753) (lf 3187075)) (node (node (lf 7600842263877932630150) (lf 140752253534230) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11511025036863824265240) (lf 811051) (lf 8456421404)) (node (node (lf 32437539397651) (lf 1153024869840420902) (lf 32437539397651) (lf 32437539397651)) (lf 4094107697) (lf 1711436586065690684) (lf 1135002771931185198)) (node (lf 1368103) (lf 114912724082829) (lf 3359035) (lf 112158642487372))) (node (node (node (lf 598057) (lf 7010438366023221690382) (lf 598057) (lf 598057)) (lf 7010555477762724118670) (lf 6510305367) (lf 9060433948)) (node (node (lf 14027071633) (lf 846766900637040676) (lf 14027071633) (lf 14027071633)) (lf 1548349) (lf 7315497005) (lf 927828393113272350)) (node (node (lf 1279055281468375052) (lf 8560145030894435418160) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 125908377182403) (lf 3514795) (lf 98964502954036)) (node (lf 7046832169) (lf 5436465223) (lf 3260741) (lf 116554675732564))) (node (node (node (lf 2885902347) (lf 140752253468686) (lf 2885902347) (lf 2885902347)) (lf 97318457409704) (lf 8523538511) (lf 102262098051077)) (node (node (lf 810731505810817156) (lf 936849888300892216) (lf 810731505810817156) (lf 810731505810817156)) (lf 68723570810925) (lf 16040714415) (lf 837764095133827116)) (node (node (lf 105014032031895) (lf 8560145037491505184828) (lf 105014032031895) (lf 105014032031895)) (lf 7047028807) (lf 3326223) (lf 8456454198)) (node (lf 11745468587) (lf 62127843434573) (lf 3342681) (lf 138546787434582)))) (node (node (node (node (lf 1335429) (lf 846758100450377748) (lf 1335429) (lf 1335429)) (lf 97318390292645) (lf 121510599237781) (lf 3285391)) (node (node (lf 918828891648401540) (lf 855771900197453846) (lf 918828891648401540) (lf 918828891648401540)) (lf 101167217803412) (lf 13208364209916567371814) (lf 1135001672419213340)) (node (node (lf 10805780631) (lf 140751985180760) (lf 10805780631) (lf 10805780631)) (lf 8523341871) (lf 1777849) (lf 1135001672554086444)) (node (node (lf 55528894341157) (lf 140753059414120) (lf 55528894341157) (lf 55528894341157)) (lf 13758980291) (lf 3375405) (lf 1135009369001033786))) (node (node (node (lf 1220741) (lf 7010555458514021908492) (lf 1220741) (lf 1220741)) (lf 34637904994343) (lf 12691760790363645214744) (lf 3416479)) (node (node (lf 5435957263) (lf 846764701211131930) (lf 5435957263) (lf 5435957263)) (lf 1531963) (lf 1941675) (lf 8456503324)) (node (node (lf 102815008776339) (lf 6936804530807277813808) (lf 102815008776339) (lf 102815008776339)) (lf 175926021652528) (lf 141304224522429) (lf 1135002771931217966)) (node (lf 783718705347707014) (lf 114912724033677) (lf 3506491) (lf 113255738163278))) (node (node (node (lf 1384583) (lf 855771899660582926) (lf 1384583) (lf 1384583)) (lf 8781505959233624260750) (lf 6510272591) (lf 810734803405406238)) (node (node (lf 1812111379) (lf 936839992696242214) (lf 1812111379) (lf 1812111379)) (lf 8389107771) (lf 16980484301) (lf 86869875015710)) (node (node (lf 2080595983) (lf 1153030368069730352) (lf 2080595983) (lf 2080595983)) (lf 8412670170696942895236) (lf 3211529) (lf 102260621656118)) (node (lf 12416524455) (lf 114912858300615) (lf 3260743) (lf 6443188310))) (node (node (node (lf 13624254603) (lf 855771900063236116) (lf 13624254603) (lf 13624254603)) (lf 97318323159184) (lf 193520556769360) (lf 8926216278)) (node (node (lf 1237015) (lf 140749837697080) (lf 1237015) (lf 1237015)) (lf 139100906021045) (lf 13577312605488510795824) (lf 94564040491052)) (node (node (lf 855771900802187414) (lf 990906279847919676) (lf 855771900802187414) (lf 855771900802187414)) (lf 5973352521) (lf 3277077) (lf 918836584605384762)) (node (lf 11745452195) (lf 114912858317001) (lf 3490139) (lf 125351037239386)))) (node (node (node (node (lf 1204363) (lf 720657313635139596) (lf 1204363) (lf 1204363)) (lf 97318390243469) (lf 120960776315028) (lf 3482023)) (node (node (lf 81605370651179753903570950) (lf 140748227002390) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 31339772698647) (lf 128108407095464) (lf 954862082686615580)) (node (node (lf 12416393365) (lf 7010555471708161441828) (lf 12416393365) (lf 12416393365)) (lf 69823216705583) (lf 140753059381432) (lf 837765193974366254)) (node (lf 125905692565667) (lf 1679437) (lf 3375413) (lf 1135009369135480890))) (node (node (node (lf 188423) (lf 7674692288364302270476) (lf 188423) (lf 188423)) (lf 91277957943850287122169894) (lf 14564368537) (lf 3539325)) (node (node (lf 9731956877) (lf 120957017735194) (lf 9731956877) (lf 9731956877)) (lf 94905178115550791936065562) (lf 130857723052202) (lf 810734802801426462)) (node (node (lf 102265185853578) (lf 7305757426680649449520) (lf 102265185853578) (lf 102265185853578)) (lf 13356277955) (lf 140754468700348) (lf 1135002771931398190)) (node (lf 2751782949) (lf 121509793800333) (lf 3408193) (lf 113256140849230))) (node (node (node (lf 1646737) (lf 140748226936846) (lf 1646737) (lf 1646737)) (lf 62125695688749) (lf 6510207007) (lf 1134993976576671774)) (node (node (lf 10403111059) (lf 140748629737510) (lf 10403111059) (lf 10403111059)) (lf 68723570860061) (lf 7584211047) (lf 86869875097630)) (node (node (lf 4228112407) (lf 1153040263674527792) (lf 4228112407) (lf 4228112407)) (lf 98531217821735768226848774) (lf 3326217) (lf 112157702848566)) (node (lf 15637749925) (lf 131405666967695) (lf 3244369) (lf 138546787336278))) (node (node (node (lf 13624369291) (lf 140748226986004) (lf 13624369291) (lf 13624369291)) (lf 1482805) (lf 64328477483045) (lf 8926265434)) (node (node (lf 84023517546404981246148614) (lf 120958896832572) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 138551150198964) (lf 13651140117477859147826) (lf 1135001672419557420)) (node (node (lf 88521290481808) (lf 1153049060572987452) (lf 88521290481808) (lf 88521290481808)) (lf 14027399367) (lf 3227927) (lf 927843784262795322)) (node (lf 12550758539) (lf 114912791199888) (lf 3473761) (lf 8456503386))))) (node (node (node (node (node (lf 155659) (lf 138546921832538) (lf 155659) (lf 155659)) (lf 33538393350157) (lf 6107619411) (lf 3408231)) (node (node (lf 80999653353768227677749252) (lf 1153035863748902932) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 93091568025196665124454420) (lf 128108474179749) (lf 8456454151)) (node (node (lf 1677910037) (lf 972885282389688388) (lf 1677910037) (lf 1677910037)) (lf 4228341807) (lf 7852564533) (lf 1026915279752134700)) (node (node (lf 10805772432) (lf 8560226106682844512324) (lf 10805772432) (lf 10805772432)) (lf 15638012101) (lf 3391773) (lf 102261024538682))) (node (node (node (lf 1597603) (lf 855771899526365196) (lf 1597603) (lf 1597603)) (lf 6936768500368374268044) (lf 5973401623) (lf 3539315)) (node (node (lf 113811198828687) (lf 1153024868766679062) (lf 113811198828687) (lf 113811198828687)) (lf 3825655861) (lf 909411) (lf 116555749425180)) (node (node (lf 1269787) (lf 6936768496512700645414) (lf 1269787) (lf 1269787)) (lf 4228358201) (lf 1711436586065756268) (lf 95663552118830)) (node (lf 8412490009117514285188) (lf 12249124497688531386380) (lf 3178809) (lf 112156629221452))) (node (node (node (lf 1368199) (lf 1153049057351761932) (lf 1368199) (lf 1368199)) (lf 131404458762415) (lf 16913244372) (lf 3473791)) (node (node (lf 11879456909) (lf 1153024869035114522) (lf 11879456909) (lf 11879456909)) (lf 855787295844155546) (lf 8389501029) (lf 837756400565698590)) (node (node (lf 33537050976269) (lf 1153024870511509552) (lf 33537050976269) (lf 33537050976269)) (lf 97926681115941660810297348) (lf 3195139) (lf 98962489655348)) (node (lf 3825541157) (lf 8707854107422429315212) (lf 3178821) (lf 116554273046612))) (node (node (node (lf 1006739467) (lf 1153025967741452302) (lf 1006739467) (lf 1006739467)) (lf 97318524526761) (lf 8523571279) (lf 95666572017710)) (node (node (lf 83418980732527781374738436) (lf 120958091526192) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8389107757) (lf 7449927727) (lf 783720901618548780)) (node (node (lf 88521357582479) (lf 1153035866164822072) (lf 88521357582479) (lf 88521357582479)) (lf 4899528773) (lf 3211535) (lf 6443188278)) (node (lf 3959791659) (lf 1071970524325265550) (lf 3211609) (lf 138546787385430)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8456634464) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 90673421238059478307651596) (lf 12544308436063486623764) (lf 3391851)) (node (node (lf 774698310208405636) (lf 7010456384819777716246) (lf 774698310208405636) (lf 774698310208405636)) (lf 846777897163456660) (lf 129757741613220) (lf 837764092583575580)) (node (node (lf 5972893717) (lf 120960239009872) (lf 5972893717) (lf 5972893717)) (lf 4228309023) (lf 2105529) (lf 1026915281496997932)) (node (node (lf 11476967587) (lf 8560262142076933308496) (lf 11476967587) (lf 11476967587)) (lf 1663051) (lf 3260709) (lf 102263037837370))) (node (node (node (lf 303109) (lf 140748226920460) (lf 303109) (lf 303109)) (lf 8707709974640019669132) (lf 53332287348821) (lf 3219847)) (node (node (lf 1187857) (lf 738678310154043418) (lf 1187857) (lf 1187857)) (lf 12416622761) (lf 109412288176133264657432618) (lf 6443188252)) (node (node (lf 50029725442067) (lf 1153025969352065062) (lf 50029725442067) (lf 50029725442067)) (lf 1441185969646010416) (lf 14020088513050675347516) (lf 95665968037934)) (node (lf 56628540203047) (lf 121509793849485) (lf 3391803) (lf 112158642536524))) (node (node (node (lf 79791760605869320014184452) (lf 1153003977508569102) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 8781442908838841073806) (lf 6510305359) (lf 9060728860)) (node (node (lf 14027202705) (lf 120957286219812) (lf 14027202705) (lf 14027202705)) (lf 4094124085) (lf 16980484325) (lf 954849988461625374)) (node (node (lf 1302559) (lf 1153025970023153712) (lf 1302559) (lf 1302559)) (lf 125908377247941) (lf 3547567) (lf 1135006070466150452)) (node (lf 7046897705) (lf 44535523106831) (lf 3342661) (lf 116555749474388))) (node (node (node (lf 9597722763) (lf 720660612706942996) (lf 9597722763) (lf 9597722763)) (lf 797232803100295312) (lf 8523538463) (lf 102262098051079)) (node (node (lf 954846693886673028) (lf 972878685319921720) (lf 954846693886673028) (lf 954846693886673028)) (lf 68723570810909) (lf 62129454063665) (lf 837764096207568940)) (node (node (lf 105014032031887) (lf 1153025970828460092) (lf 105014032031887) (lf 105014032031887)) (lf 5436416069) (lf 3178773) (lf 8456503350)) (node (lf 11611234467) (lf 62128917192783) (lf 3359067) (lf 8456552534)))) (node (node (node (node (lf 1138823) (lf 846773493613166640) (lf 1138823) (lf 1138823)) (lf 97318390292621) (lf 119311307415701) (lf 3375473)) (node (node (lf 1171471) (lf 936836693490270230) (lf 1171471) (lf 1171471)) (lf 103366241058964) (lf 1908841) (lf 95663551791132)) (node (node (lf 12416393367) (lf 17181671584) (lf 12416393367) (lf 12416393367)) (lf 8523341855) (lf 17248887001) (lf 837765192095285294)) (node (lf 88253503491431971867082756) (lf 13758980235) (lf 3457325) (lf 102263037886522))) (node (node (node (lf 1351813) (lf 990888684440387596) (lf 1351813) (lf 1351813)) (lf 26941189316623) (lf 12691792317210438467608) (lf 3441021)) (node (node (lf 3288473613) (lf 855771900465889306) (lf 3288473613) (lf 3288473613)) (lf 94905178124558541550665770) (lf 1958091) (lf 138546921832476)) (node (node (lf 102815008776331) (lf 1153022671488221232) (lf 102815008776331) (lf 102815008776331)) (lf 175925887434800) (lf 139104127525053) (lf 95665968070702)) (node (lf 92370185240710) (lf 130306960662733) (lf 3522875) (lf 113256140816462))) (node (node (node (lf 1646727) (lf 936836692953399310) (lf 1646727) (lf 1646727)) (lf 1450033) (lf 8523620439) (lf 837756401169678366)) (node (node (lf 1812127763) (lf 972868789715271718) (lf 1812127763) (lf 1812127763)) (lf 33539064504365) (lf 16980484269) (lf 86867861782558)) (node (node (lf 4228112411) (lf 990906279042613296) (lf 4228112411) (lf 4228112411)) (lf 56630687948871) (lf 3227913) (lf 102261024309302)) (node (lf 15637749927) (lf 114912858300559) (lf 3342663) (lf 125351037190230))) (node (node (node (lf 10403045515) (lf 936836693356052500) (lf 10403045515) (lf 10403045515)) (lf 3691421747) (lf 827491) (lf 8926265430)) (node (node (lf 47832447000599) (lf 855787294031331388) (lf 47832447000599) (lf 47832447000599)) (lf 139100906021037) (lf 958515) (lf 94564443144236)) (node (node (lf 855771900802187406) (lf 1153035866433257532) (lf 855771900802187406) (lf 855771900802187406)) (lf 7047094345) (lf 3326229) (lf 918836585008037946)) (node (lf 12550791339) (lf 114912858316945) (lf 3539291) (lf 6845890650)))) (node (node (node (node (lf 1335435) (lf 720660612170072076) (lf 1335435) (lf 1335435)) (lf 130304007577765) (lf 118761551593620) (lf 3539313)) (node (node (lf 81605370723237347941498886) (lf 1153012774138593302) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 34638307581975) (lf 909421) (lf 98962489376796)) (node (node (lf 14563877013) (lf 1153018272636338212) (lf 14563877013) (lf 14563877013)) (lf 105015911243935) (lf 1024123) (lf 837765194645454894)) (node (lf 125906229436579) (lf 44535388921869) (lf 3424565) (lf 927853681880711244))) (node (node (node (lf 319495) (lf 990895281510252556) (lf 319495) (lf 319495)) (lf 105015240155307) (lf 119311240331416) (lf 3359103)) (node (node (lf 10805715087) (lf 1044923084815794202) (lf 10805715087) (lf 10805715087)) (lf 105016045559963) (lf 7584194661) (lf 837756396002263070)) (node (node (lf 102264984453258) (lf 7674692308155511570480) (lf 102264984453258) (lf 102264984453258)) (lf 13624713411) (lf 139104060407996) (lf 95665968250926)) (node (lf 3288670247) (lf 130306960629901) (lf 3440961) (lf 113257214591054))) (node (node (node (lf 1384601) (lf 1153012773601722382) (lf 1384601) (lf 1384601)) (lf 7583703087) (lf 8523620383) (lf 86870345105438)) (node (node (lf 1220629) (lf 846773497706807344) (lf 1220629) (lf 1220629)) (lf 4094074925) (lf 8523751535) (lf 783720898934194220)) (node (node (lf 4228112399) (lf 140752253747248) (lf 4228112399) (lf 4228112399)) (lf 927851487757353094) (lf 3195149) (lf 6040502326)) (node (lf 12416589993) (lf 1071971074416656582) (lf 3375445) (lf 8456454230))) (node (node (node (lf 7453250302387237781643) (lf 6936768486617095995412) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 31339638464533) (lf 57731139018789) (lf 7516930053)) (node (node (lf 84023517546408279848181766) (lf 140750106132540) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 138551150198956) (lf 8389566565) (lf 94566456410156)) (node (node (lf 88521290481808) (lf 1153030369009254462) (lf 88521290481808) (lf 88521290481808)) (lf 14564270279) (lf 3277079) (lf 927843785336537146)) (node (lf 1417261) (lf 114912791167120) (lf 3514795) (lf 125352782102618))))))
set_option maxRecDepth 524288 in
private def p16682 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x135422185388c53037408043e1896e0f82313c33d06c5188628f89aa8c3b005c50844fb872213ea30dc03313851856292899e8c2700f450d461183be28222fbc51f0bed182e08b82b28c0313844f041b383ea06ca2ffc11d13890aee06389c68333149415d40e5805a0392017c02f0331065e0178196868b00c41a2434780620d1a045c02b0115021e0158086811300ac04440fd807a03f207dc03d01f503fe01e80fe81f300f407c40e9805a03a204dc03b0135027e01d809e813b00ec04e40a1807602820d8c03f03610d26018834881cf00b4073435b80820d6a1acc04106b10d76020835c8b0f18d42c345d58c6a18022adc6410ab5168632085a08b9b18542e645938c2a164a2c7c6150b1d158e30a85628ad718542b545cb8c2a1752007c629001d171631485ca8b2318a42c8457d8c5215f22b9c6290ae516662e285988bc717fc2f145898bfe16222fcc61d0c21178630e861a8b3f18ac2cf45cf8c5617822dcc5b90b9d17b62dc85ec8baf16e42eb45c98bf2182a2a3c62f0a8d157631785c88a8b18b42a244fd8c4e13f22adc62109f912be30984ae809f157402745558ab6013a2a9c555009d15262a9804e801f152400745478a8e003a4e6c4dd08f227c215bc525056d0ae629282b8857b149415e45278a3e149a296c51f0a5911062918440890311dc240448388ee120a1a0c0490681090e0e9824286c301241b049a389da2792418c1d113a51cf601a89cc8e23075c4ea46e5806a273a0dac047036906de02381b686c701241b1435f80920d7a0dcc0470371069e01b81a6812700cc049409180660242078c03501e103be01a80ee81db00d407640ad808602b2081c0450205041602281048153010c05440ab808602aa04ac03301290406022810081e700d407941a5806e06920d5c037035506a601b81a886a700e41a9435180720d421aac03906a9081e28f89a280f3010c03c4203840e080c41845458a8a003a1ebc3d704be099437243d78e7a096c38843d5924e24d414e88a080f3030c1eb807886830f541a0407980f202aa51ac4c9032a0832519c867046e24ba508c0210736284231fc123030d04e600b8019027114be28f852e892b11e427381af092916b628f863e8aa315442d64a3189fe131c294c51f0a51165e30e8596945f248c442827f12c528b64588871028220824edc1e913f514ae28f852a933f07a44cf496d90fa20bc0a088c08c7f14a44ed863e92d725b423f896a945720940a088b48a5f14bc2d64a298c7a153c19745418a3e15042944a2783ce0b444fd4a2584ee0a9c1504a238b3616ca50eca1d009d28861fe85ba8c0b187430245578c52155c02746038c0618ac31b4a1f8bca15e631685789413048450446238c6a188c27e45718c5e15c221cc371087128762af85549437034c07d47b78f6e113422784510f751ede3db87c308c21fa23dbc46308ce1eda50cc7bd08da1f5250bc7df08aa1f023dac45708b61ed250ac81114271fec23187e694230d8c1f345a38c56168a507c5070c4b18ac31284fc8acb18b42b24a0d86160c443ac455f8c5e157a505c1231413032c0324a07819a01923ebc4510fad28160908a03819a061a2acc04f0ab217aa500c28905f927fe06585e98242061a2eec5e90c5217724cdc0c300c904f64cd832e824b0494032413b827a007409d45f789960b9c29645b78b6e17142fb44fb8a4a04c427d49fd8b8a16da304c61d0c112776292831b13b918fe31f89e893f7149418289dc8927033c200806304e90d5e1ab849293f3126427949f7870e0192319c559009d16ae2fc85aa8aa315442ca46118c2212ba2a5c54b0c6527d605383e28bdf19042f74271866618cc31a85bc84db09c402d826c836706cc12a460d87360e6401445f58a42149c2a0c9e309c7148427185408a9b154430684ae872f15342fa4395872e0e5401449f384ca13ca4f8c4990929176630e85d893df18cc31a861893db266430b49d189b227424f5c4df13d314842a049e7899e122a4f2c0a703ee0c7c12849e393b618fa4f0c1e504ba08f24efc0c704e5277613d82b693b71904318459b8c3a166a2acc6150ab10d8619e83608487011c12181b493b300dc0e8818d0351275e065818693ab0e044e549d3831a069a1a0c34106bd27460f884bc9397011c4e549cf81b603b24e6c0db023a03b24e5c1b7004e0d8a4e4c0490702019248cc91909de24424e3c22104e9271606d828b01d9270e047809109b208a24e0c0c502f9023e019808e8b1b18bc2c64015808e00524dfc1d1008e06340db4015836e005403240018016000c000804f06b2154c2e8c62d0ba114be2a886310a5d13ee15e84fb088126f6267853a93770e2c03244a1894214bc31889b98aa216b431082b7095a13f2250c4a1094a13f415b86250c5616c2409c059087d20064098800936f13b41f343fd8c8216b21fcc3f900ba0ff2409c4511025267623b8507099226724dac44309aa14fa4d9c2a7066126c626a8538935f05d41228172935b15f431485688b871924199854f8a9e170a4d5c52d094a0ada4d4c34b0051269e0d189a5869e123a4d1c50309960bb429449a18c8616be31a85ae933f09e415b499d832a120a2edc5650c5a176a307c541095e190c31a860e933716ec4ccc6410c7d060e1728085104906060c080590305265e02c805f04e9) (ReplayFast.packedGroup 6 0x2bfe54a857b0ae2041c57f8abf08f609f40d44b5f820e00f45ae801d07160e1c49f893b090a0f944194b5d96ba2d7c49a4aff881a0cec54a8aff068d2dce091803296e310a421a4b6f82c62b125aec1bb0046144c5ae4b6d8a32251a5b5c1b5124d2da61c0836296cf050441980c516cb0ef40484b6396c620ca503c01900260e0c5034b63873a2d86062809096bf06ec01181c116a92d764a281c316a92d6e055886096b3144c1494b57812220ca5aac1b7124d2d4e205840d06a224ea5a8c33d06f60d425a7c385087d2d3605c83a101112d2e034808896930da41ac4b4783c601925a2c123163302fc0c24b11820e2c645884b4389660f9a5a0c0b107420f44542462982c218a259fc0670162027259ec3730aa52cee06e8102817b01bc05e80908cc310ac1ac465f8cc2197c0324b3981b62a0a1b6c04106d92cde009801900c90046008801700c90cfe19f8352966b010419d89ce96670a2439e407380e601d425e4b31890e0d4a549c38715252cbe11d809a95d307445744b2d879e0272595c151046e026a594c1510aa92c3e0168b0e964f00b40878375161d2c960b38ac49647019c1d0808a964302f40474033806603140324b1f8712100258ec2cf060e185253fc30b14fd04f618882a7027a27a258dc2f907750f961b2805d0b8e0f941ce8090842710a407d420b841612941094a83823e2a0a409c05d102500be0de8189005d2c6653680e69377033c4dd4b1780620dc43194b1580d6026a303c229045e031c04845d5890217543034b13820e2c4606980f8961f18cc2ba80e6815302f403780a8955701845554b0d822603640774b0b8236061a584c11b018a061a583c3b901210916060824504e52c162bf80fa960703ec50f843281e3036c0784b01816218ca57fc5cd0afd2bf605183e295f70e0c06483b508011d5e185875695f30ee4064840094331edc50c475786221d5a57bc06100be127257ac05b030d03ce20a80f290d30e2c06783fe8f170c145138a2106651e1e23184510f0d1e163c284570f15213e01e8869109d15662ac843295e312c425a825095df10d42e585ea90d300fc42f804110d22bc40db802315de040a579c11902052bc6020886900c6017c1b1802502052bbe030805f13952bb60ea81b695d70364089810295d306340d241fb83f60b0a573c48f03ba1222572c4d9045d2b8e08f86e4948703345214ae1808a010c0bd4adf819618fa0d5c1db03552b7620f83bd083916162b5858495b70bd429d435788f20d5a08bc11702092b66269822c95af27f432489e895ab27a425582b693e70994106469b898a27ca2a6c54d0b291a660ee81aa8d2f1a6434b869a95a7112448b4ad189be130c1f884f0959f125c12b84f28d2f114434b49a789b2269a20dc28d08352b362e189e895970a5c148811d01dd28fe2608a3e9593068c2698228958f07c41644a4d88ae29d2405c4d314992006400880a958b01bc05e808f01222a040548ac3872613b4552456d8bae15b2560c41515752afe20683c981a603a21e0c4b1096e0f0a1dfc3c909660f021d7c3bf075e12f255ec1fb05912a8e1b3833b01ce2a8c1a24abb823603ba242c02b017215221d9c48507660d4a55cc023003e04fa01cc121017e00e255bc38b08012ad62af855d01160d240ff847b03550f96206833b06890f861f083e495670c54183830d0eb52ac6067840094c7017c531400d81f200340d84aaf84e6077c0f0851c955b05a41f14aab80ba061a554c4b1096e0f12553c47312b12a9626c8a54954716e42bb4aa187fa16ec1984a9f80c6016c1ff4a9d819609cc02f81869537031431f436d86da155a54cc4c10a060b8c2944a978bc217021ddc4d70a7d0eb61d683bb09792a5608780d3085203f2549c48706a92a4606980e6951f07440da4a8d81b603ba545c3db06bd2a2606a814101cd2a1e0388090950b019c04e80890abe159a1fdc05907f5027e033809e950710540774a8180de02f40554a7f933227a2307c5250c1e29f627c8a7b93d229e64d082b693ef076c0d34039807227da53bc321014e0c8a53ac4510e4d172622b84630fe91556035809c893715542e4849a94e7101c20187d08823140c208462786f6189a3f5c189032d1f5e3f587d70fc103ce08f80f293c7278c2964a7184ae093a207c42f01c6100c2074a6f818a0252536c5710af529ae17a853b096a0b22534c509054e09dc533c0e30509299613c82cf05711bbe16982e50ddd298e02c827294c313ac39c4a5f89ae0bdc29d42a3854e09dc151477f8efe0fac3bc4a5d89ae14ea52dc1950a0e120252cc1ed0459295e0f6825094ab07b425e4a5383460a5a4d9c2e31365294617488fe93a7140c4e94a4f89960bc4106410182260402526c1a30915292e0fe82c68a570bbc281852a9493156c3184a47897608b2522c27b0571290e06283c29483016c02f817e947f0ba42964a3d80b2100251dc1a31473134c2474a3785ea14fa50dc2790579284627684bc94130afc19149f1898e13fc29349e583e20b0a4f0c073011d178e0c089048823038c17784110a52178c31d49d5823a0aca4e9c2ef0a51273e1a285b9009d242e48a890b085222724e3c1f704a9271626784889387094412981f5036d26ae0fb82c2933f068c14846418af2152231ac077015518be268834f091118b626a853a8c57)) (q (ReplayFast.packedGroup 6 0xd5602780dd1186038443f80d106ba039c54485b911be20cc592837d06a90d76057804f0032004c1ae893b06f60db6032811511bd0d7646f85770bda013c05780011282038408a8b3706fa24fc2398438813f18cc2f58436813312445aa404f914200f40178945000225041bc80e110fe00b45ae802307aa24f421488df013224ec02780af018a02fc066836d0a9220cc430893f0ad217441e7809f06ba08cc2488b6a813300044a0802f128a0de4070887f005a0cec04c8a9512362afc13e827f126a08c609082b2809f013c49f83830462250a027c02f128a00044a080e110fe007423d804f10662d944a1404f805e25140008941007a0de40708b5d01a2008c242857901fa06dc027447b807a0de45ae801d12862d94419861b09090f56450802f128a00044a0837901c221fc5ae85c706fa0dec49f893b081a109c1ea4349869209f423d847f0352246a1eac03d005a11cc21985590bca02e405a857907a9186e2bc86130b1b053c0bf4355927e02d443040018002237a07ac0c9160d00061aa893d01ea228401e802f128a00e449f83770246038443f802d16ba10ac1e68001070a24ec19d83590ba2175c2a484850b0602d41eac8330c2621840a78ac480030f34215803d16ba0064009803300ca20cc05780bf090a0004430856502b62cb21aac02506a103d601280f5127a0d461bf836281eb0374461802f128a00e449f83770246038443f802d16ba034400c8013004a010407a893b070a16e40198065106602bc034836d161e15842058089073a0d4207ac04101ba230c1bb802d16ba03d4419814100d202e450e8b4c81eb03744618123005a2d7406283cd02fe2c940a78861016a0db42b4855481c321fc087810d1282145449a403987122bfa017c87f003200e4017810f01c1013e08a812107a900be01c887f004a00bc205804f1282103449d8943070e0ef41a8404f8032013a017c039003200bc070c941009f186c5bd402f81ea24ec01c8b7d005e21fc5ae80d1009e2c9c57d893e809f013c017842d01c200e207ac87f009e00bc06880e7085a15d401c8b7d16ba2c5c070cb6d015e21fc48d801d126a0a3c13f869d15ba024201cc87f16fe20cc01c802f10fe034400c8013004a039c07a80af009602e405888df127e21841c58aff00ca250408a80e1114215dc2f68b7081eb20cc01c802f01a221fc5be8b5d004a2c3c1b280f506d62d6a07ac87f005e20cc01c80f5073a2df40688b5d161e0d94012894106aa24ec1a8841312850d561b2836f16b103d65be80d101ce15d42b18089001601a403388c310c203744508b7701a22d74587836501ce00b40128b27139224fc070ca8b127900e65be802f009e246c43f802d16ba034400c8025081614444a0810f081a24ec4a1838706a20e741d8893f01720dd431985530aea157c072808904fe019c49a88610072237a041c3b106a100be027891b10fe020c07080e311be1fac41981411186250c06e88a116ee03d401e840b005a2d740118025081a2d4c49d83b106aa24fc23d80b906ea154c2c6802f16a91fae00e8019018a024430d8941081a24ec1de89428c370e345b9441d881a2d4c1de893a8107237c43f841d0b722284027891b01062cdc5bb80cd127e02bc083803d005a2d7406883750c6615d4074827f16da24d2041c87f009e10742dc88a10c3620cc4a18107007a246c0168b5d01a2008c02c81230242250449a827f01d215d42c780830fd62d524e4c36b1529020e5ae80830c662c5c1ba893b127e08c61d88400844f089c25a82308c37041c48d8b5d01a2007400c80230066031404781210c3607fc49a81ed04fe03a42ba858f0fd62daa2dcc01901ba230c0a088df10660454019441d80ba0d941c0838b071a0e1c49e893f128224ec08780f51142107446f40f5871a2504087838712760e0449e833b071624fc1b2805d01a200742148b5f0ba215e45a4821307960f3c07a441d805a2d7400e80dd118605044198b25012221841ce8aa2809f21fc0168b5d003a006402788a101ba230c2dc88df022a2dfc4e4841d028220cc4a18033018a2c9404883b916ce0e04430839d127e24ec49e8aa3816a2cd24e4c02508162a4c5bc893a883b21fc02788a116fe2df446f81150b722d74068801d0032004c20e8b0f127602bc03289c9071624f449f8aa301720e745ab4b7f821e2dda5bec023007e2d525bcc40d16ef14444a045b9804a0d942dc8b5b86c624f25acc93f11be2bfe09180cd166d013e027893d0702171e0128362883b008c2438b590351013e43f8107007a00b45ae80d1004600942dc804f1282026449d83871526121c598840b035209f4074841d15ba15d41d888330c660d1e05c893e813310a4083803d005a2d74068801d00460cec2068a95157e09f40d4847b068e171c2ae85d10af202642a94a95885200f45ae80d1003a15bc2ba85d10af218cc04cc359042602bc1e5809901eb053c5ad404f8b72013c07a8023036e146c1ea45b986d60d9c4a08b771275013e43f8107007a00b45ae8a9512820e345bb893b06762de402785b915fe11ec1a3840b087e048c5bdc51711fd2bfe0118aff03512de600c8013015e019409188de95ff21fc54a8aff12812dde011848703522bfe28d8292952b041c0688023004a2a542bd857115fe24ec5498487081606a45bac27d01d1) (ReplayFast.packedGroup 6 0x7a453d4a858f0e12ec1284a7d814e05e2369c4b904591b2e23186d28b2b29fc2ca46c38d961b0c3cb48819332165239cc31510fd1a46440870b05d21a42384c46f0fa91b8e371870904b61ce252ac2e905a61e523a7c0c50bd10b8e171874f05c21aca440c2e705ca1aca238c52108e113e629285af09f121fe27589e88d871b2c18b86c289fb220c43f85351101129e2d884a688e311c427e862513fa129e3228ad488e312b425344698a6a22d2233c46708d211c423587bc88d31ff423487c28d970c2c18486dc88cf1b7436b84670d9529264bc8971081a221234fc30b060e1cea171c2e905c61a7a311c86502b6229a27cc4f90c4528a620184a0943b0e4c1e146e384ca097c37146418c8203ea503c99713ad16ee0a3881e8b4316842dd4185824606124fcc4d714a9133e267848e93ef097c27084f493eb01cc04944a185aa147c182827b094113e625684f9056d27be26883c293bb1db4186873693a3050441649c989da0f8a163c1f7063e0b1a2c9c4bb045506c60d885930afd1cce381825b0e6526ee1868601835e18020ccc30703d206624d4c305148905f60b2817c934b09943c5494584ca0cca4a1caa114890e7e1cf84f48d2b0b4c1688694899b0214266820e927f0c34199426b80be0164135493d828e23f208ec11d151924ee0f882f3059124d617989e492370e4422048c380e60242303c60700e208ba430c0c70129039607282c890431384279473f863e26aa389c8b1028a2082245c73f09161c4a04cc0c90131213e0f082748e7f099412d873e9063011402181788fd7033c13a46e7861a1d92245c25f0dcd1226262820e8183030413a419f89a21224245819f13511f3e2478ae703491e1e27689f48bf30c444f544fb83ee0c7c16544af872212bc2fc89fd0be613ea3c2c0710125045e08b80db052e27dc14941179596069c02f81db01de0a4a089c2a1047a166c2d240a381460f82082c117020a044c1494481898e13fc240434989c20d223c1c1f104511a9e3c186a702621f3a16fc4df05be099409e469d84be27e2330c4e709320d222a6c25d03ca1534107401f803e07bc30345d5897e12642ea84948c6b0bb40f2825d040e28d42cc863c892b126424a461b898216b21a4c4c10691184e0358b2a8c171e1c3c2410181b20402253c4a714f9000e05a80028427042c10945ff816a2c8a2f5c0b11509155e0858abe8767031c2ab41a983ba06a21c0c38b07650d761c0835c84ff0bd413f45db870e2cc2272c1d7036d0d5e27283568b9b041c3094035806a17fa15dc1df057516e60378b208aef046c546437b8076213a1a0c37d06810d861bd8360806f00dc418425589da029c12a456386362b5c4ee455d85c6097c5148a98877b068c51d83bd15c9129617c853a893f127c2528a7a824b077c092455783b2087413a455381920252248c03d0216155a242c489034d06a624381a888f7176c1f94439897212ec1f3442980b20ffa20ec0c907722a1a1f2c071150e023c4e8813e87b3033431f43d583c226ea03ec07d00f612f21b6c0cd08010d761ec835e86b70634547435593de13d21a4c25f09e50d1e4e982771491094e08d817c849b094c25c824c84ff0b0c072c4b50a7d038605f86348157031404cc071011d021e0698b1080d30dbc19d83cd0cc1013e0838a908003000446f404189a22692000c0010073017c57a402f875a0242009c03106de18ca000c00111bd00161bf8064800701ac596400180020064012811b000624fc0028b37006620cc009836916b5004e06d88c301b2228405f886102a201a401580af007a2d742e3893d165a15a44a185570216250420a8812800b017458580008007000408d80d91142034400c8013004600e40668a071282019449d810b06ca0e2c1be8945127a10a419d817f029e084c2bf85cb013100065ae80d1003a0064009887f005a00bc4a280e1000225041bc804f01ba230c05588df022a000c49f80cd140e019449d837d081a24f40208b35161e0e740a08b568007013c46f81150002250443f8003081a24ec0028041007624f4430837b017e2cda002c01d10fe013c06e88c311be00044a08003081a24ec4a18b67015600bc4a2837901c200b45ae80250aa6157c002805d018a2d4c419839d1695001643f80d1003a013c06e88c311be00044a08003081a24ec4a18b6701c200bc4a2837916ba02ac01686330aea039413e85530abe008c5b2883300d2021c0ff81a5123609fc30589348007237c055804f01ba230c0178945000225041bc80e110fe00b45ae80d1003a008c00185b902820174419894316c22c945b2839d10c224ec01d86330aa615d42ae834901d1000e02788df022a02ac0178945000225041bc80e110fe2d74068801d0032004c58780e7008200ec00180050aea24f443085630b9a02fc032837b12762d345b183448157013c000894110fe02ac206893b1286237c057801d022a281c5b28346815702bc027801900260db4027835d06aa24f402780dd118600bc4a2800112820de4070887f003a008c1c1893b067602ac41983e50ba20f5404cc09906b50f56000894106aa109449e40ab815e02c454488df10c215bc0b380ab0ba20f2c212835886bb24fc05c80b511be20cc592886086ab00044a0887f004a0d54205840d1276250c1bd8b51083a0ec41a3c3471065))) (q (q (ReplayFast.packedGroup 6 0x1b4422f845908a61f7a368c6d10db6113436a46d188ae1144368470f8f6e1c3a364cb5508a2117c364401180222cdc09f47b580c6017c21f470f8f6a1f043fe40e585ea0392383c2e102791be638786f908ae1c1a15bc279059e0ada4bac059056520fe228861788ae1bd2307c13505890e7e26a84d7073e154c4bb853112e90e7e4208531107d086626f81e704ca0c2c1688a7f0b2a183c30b839e83c7018451e41b183ba078c14a41339476202204dc30b13d22684532402f81920864039802e801b042c5a5400981ae05440994007837e00342b4809b000e00240d849c783b20a422cac1e709be09942ca8488935b04c4169846988d222f24cdc33314421852410c25d1041134e1a680eb0051047626981f105e624ec0d1811d0c0d19d633a899a800b19d4002419f8cea067a092c67502490f5633a83d492af19d450546118cea1842306c6750c190e5633a8394805319d401440658cea01924a8c83712ae0e844a8495b92b614724a0c841040a248a07cc10901f1147e270851e8a0f0dd4283469d897e1a72363c3110d8d0c66281831887370e4c4a0436786ce26b203fc39b00fd171e1bf85c6928b02c457a454d85b6251228fc4c50a990d1e28f83468d3b137434e43e5818a0f924cec50914cd1e2e26289f28d430b443c5438d860a29120f0c675071a0784505461d82c20402005c15b020e034c215800b1609141e2398a1e85db0bc417686a0881f142420744c9810a20a208fc11f082a10fa16bc0c307fd0af61e58b5508ce113c36d409d8cea2a12005c56b0b9602740058358850f105c08f8b4e8507048c21f42118cea265c1ea420d814e13b418f89c6832b01dc30e410d898a079412e820c81ab0b5c0f38279032a141c26486390c6e18c430285970b3e0ff44ce820d160608441418287057a0dcc0e58141021a0352010c021004a04fa5b3c2f305210d16482832b11e907e61b88344814b042c07d407f83f2029403f477d87e20fb43be4b6385ea0a5a589c95f10c221122dbca450b6e246a50fc10f084e056c21b8a1f0b99171e2e38af2939f0a6c589403180620e841b789ce96c312ec1e14441880e11025afc9471072082448f44eb8a72135c17d423d83d208f2257c523095d138e25f831509d61a744f684e2880b0504462431d863a10125aec3f1132110160f4840496b718c44cc89ea8cfb00f404f467989be13ca33bc257134519d633c867d0cee114433a467d88ae118c33e4b59836e0932507c477141d28a6260852c9093054c42449d18a0228a24d2c87b13a222f2345c4d904551a1616889a48cf31a14345844d0cf117d626085f496af04d427d4b01805600ec5804b0f862e0c243904217842e27824d6c33b06b106c60d880f88bbb26b458940d581aa2c3a1f9c37507e617742194ac981ae2b225aac3cb08b6119a5a9c0c504a52d3606281848a83131c27f85409433014c0c347b58f6a2862314c1150c512d2e07d85830bda10da332c29f0cc92d2620a8446968f0ee42a94b438236280a59ac6f7010a1e8a58cc16716312cc60b28180965b0e2c24e458f824205f20cbc2ad0b1e065a595c2250b711c5e18887168b87170c27146c7861e0c14363426b84d6275a593c8090932203a2e8c1df0fd50b662e88358850709e416c8282964301745904b2583a609d2591c44d0ffd2c8602d849c962f111c48b499b8712266a467c8cf11ce08144164b1191a220bc10288e8960f2bc41154afd89622d0a54bc05100ae100253cc50d0c55286e286853893ef1e1c50d89b6838b097c0e289f686330bbc18c4a5394a6115c52dc4630ff1294e3f284510fb5285e1888a24833b0b9c265831513c621fa00fc4d3033a007a480c4731201139e1e885ea800b0124002423d89ce08f2202c4eb142d075e29184050a12075a4e4c3931391286e1be83628947095c12643ab8262286a1d2c3ab09460e92511c60514b5285e2d689e909ee29e218dc31b13d50c662608528847b0c644ed81af144608f24cfc35b036a0754148495b83ba069a3cec0f105911576186855c823b0bcc49d8a53133e269c08e46b782ea01dc0bc46a58d6e1a94174879c92830fdc57e47c18f6e285a100c9410a6a256a0e2ca970665062e0e282010316065a070c16301c1117622e87c09607084405b820c92d725ac490458f8b1e16a21abc49906ad2bfe0658274950b0e2c5a34591814e13b406680cb150900362be859100192bd6033809a95cb2574441840d12a52b6617b83ba8dcb046c3724a1190c229bc47341fd81261e140fe82c88c0707dc50844818902180c4f8441b80820d3c20d469585aa1a52309c0b30c25296e2648a5a868f140c1a349b7814e26da4e2c343092e271235bc2d305aa1ada56bc4bb0e0529161698a44959f0fc426184f49593042c581480b90162b3c5644ad5831a06a255fc1ad04991b6609486d8894b135c252470389da1c0a538c4ed014e06b45384a5789da295a522c13114891c0e053824e8d271c0c0988692843f07b41274215842a087c25e4aa3828a20ba550c1f115b127e627689f8953304c4398452f8a5e0ada23cc4791019186e26f861a8a4f13042934a95852e036c565456383ce158a2adc40508061f520ebc0e30ab6075a548c1ed15912a3e13d8766850b0bd416184b515b5075e2ce82848373075c0dc4a8b80fa04fa53dc31d09d6) (ReplayFast.packedGroup 6 0x1c2c465c25f0d69108620a897a87d70fac1dc8afb084121be296863113320ff415c879713d61e4a360c6c102ed164628a8591119618fc40983d9063e059438780a310de14441ec863f10262a6c56f850d0c4e13c438586b50ee6050412f841512a1248642f870b0d6a1c8c38448cb8b220c8431f805d07b205a4387803f0f0d16461ec85908b7702cc2dd45918c7e1c3c051859100b6017456f81230a1a232c314870b0d6a097c488c06b129e0c543b748cb8b8e232a37cc6f91271219e4a788a910ce25942dd892e91232c9c406488d8982278a2c2c7fd02621e5a0a0c8870282210a0aec585116e0574446442980c210a241dc89112291be64b589210df220ea46bca6309da235a189c3130d7d235e02f80cf04ea298c55281e2912b033c55b489188e624422c2c15302ae2252004c0090b0a2ca207cc29b01f11c2e529880e8d6b27cc39d46ab8d561ad22a9c55305e20b7437645538e160b6c3ca43ad82162242064c0c9075a154a448c1111121216651e88e510b223bc44c85bb11ad0eb64f083ac9487182c43a418d95d2063412a43eb81922a1a11cc23907d528f647280b310b10f16084889883ab07541e244b5896a093a519ca5b0fc923f6368853f09ae23f2515c50f052523f647e84f109f30b943eb42cf84f20b3c27c4a2789be099456642198f42086437a4a2396422ada378c239101d0fb615883ec8d1f1bc43474a21922611cc48743fb80c20fea50fc1cd0c651ace2a1897a85ab0b5416986b290bf182c3cb40758b72024c2a9807507c51f163d780850e190fae3d983eb0f8920b647380b710592156021804907c11e7e0bc82bf02e51d56188875487db0abc03240d58c72035451143c387260f0a11cc23907da0fbc3cf4821888e1b462a18916847f08fc12384bc86ab13041aa8a288d9b055442a423987e20fb211aca33046a08e442f4405880a220a364c0c3163d05060a086d088cf260c456815910d90af615e84670d921b32262c4c510410866261821893db0b8453443c9820e0f22439c10710e500c605c8030832f071c0cb43ed8f860fb43d7445388ce1b24229431386262c3a418c1791062037401449e7857e0c824ecc62b0179259e11589d90e05217606683fe80d7253c451829b126d001e474885d0166001a004c06b001117ae42e85eb105d0976386825d0e7524c61b1833d084122fe4c189690656257a437c86f07351f5e3bf883f0e1917263eb85c916462022054ca81015202f42dc839313f119e64f589ed0cf11dce3d787a708c61e8a277c8b1117e13bc45c46ad95e605ca134c25f04ca1b7a133c26904ce0192278c4f10d6a1dcc35644f18d561dcc27848d387720fe2455c2ff05fa089414a486b816a02ec43146a38d4621aa275c4eb05f91a8e4558931053a259a0d5c28b0355001e474885d0d2a227400388dc8d2b23d444e829d11b91a3e34a868f05ce1a8a1e2c19103690f0e26c83c508260f0a452c1410286210244fc4d9045921be25b84b1019a0314437486b92b224c44b388ab10d602cc084800691170a7c14e8964853322a444f8299114921be4378a42908f234c47448439072211c2778842910f220c44584ef110d27164c8895f09de26524cdc445122d0b2e16582fe92332464474443f871210fa2ddc1090b7509461288af116c1262e4df82948de30b4c17482e50de11ade35b813f02e921be2098aa88d5307ec30786a88b770a7400343cd90ee051c4144237846e0f342dd886e860f097c18382d3127125064148145117124f603880db027d21ee2598a468da712c4369484b90f624f441643c589b20f12360cb3b02f11afe36386bf06161b022c9c4b30b251c8e12f899a8233046459d403b807a00ea1ccc8e311da0cb447c403f87c20e641b1403b807e00ec42541f5896a07d40f684848387070c39148f3853a0ab2147c1d903be0a3a46dc1d903be0a52370c26504be1b82469c8ff065a23d21dac3b50bb51be610286f890e7034c07e466384ca097c331484981860e1a3b9c457089a1ac2384c7730e1111762e68a6d009d0906120832088a7114c22e481d8f1e0c143b645178a2e279a2b6c3cf000615b41b3478b9056051445d41c38386073c469472391b6070447946a9949600a21e6c143028a207211bca2b10e5001e11b800686d30da40aa884886d321440ad888c80170da41e6800a8ceb264442283a11315080e5af82031281101620288388aa3097c39144f188a21aa2243c1e705a2289c2a8878a87470c8c48243878706100219fc10302e1090e26185e10bb20e8c4e284f0813b0484066809c842b14d446041a5808619d20c6c18f0349003606b8375001900de0c68243008e0e1c2438037042a0e5419f499b860e0b3c4cd4a0b89da0f7a464c4ed11911b1609886c48eff20fc357c77f0e011aae35584630d5d27ce39484630e6120fe41f8705089a1bfa4e1c805089a1fc243ac789089a1e3a235c14110e9119622c846b0dba1fa423287fc8d33121c34c48cb95c205ec0ba80bf00c9232605389c28f6f18b4222477f88c61bda3bec4b30962010c02483e68ee71dcc22884570e891dce3a584630e8d1c263a886db8e9a11343a4446b88d61c2436b446b88d61b2a104c20908fe1be236ac6d50efe1e4a36ac77d0eee0fbc3b946b98d721bac095868e8da3231446484ef1195117e0538af088b3)) (q (ReplayFast.packedGroup 6 0x156c17081250bf106b617b81f10ec209dc26b84df136a17e418882a70e0e191412b825f0b4608b439482a1017a0c7c55f407b80f6294a0cac3930c0501ee03d81950d5e0b7c2318766832b00fc04882f709be118c39f81e8824b191428480e3102a1892048c091024a1f943f386f705e228a431889990bf21d82092c03f0122049427d8137032a0c7c0fb870f13460e4c12a878703a61faa092c091142a118c092419d8dee0b7c3b0419588921abc04984630f4e02142a18844812300fc0118091126a24ec1798303063e05b42a1819513d2190c2a5819d0fca28fc3f3419d82660ba423187fa826725e421388a681230b8c52980910fce1d843a38311033902462a1803f02660c7c048844908c6260c18887668267118c0ca81e90ff1026e15381d6807f217c0d6803f101e04cc04d870d04ca1a843b7409b85a6026c58d8445012208f204dc7d30fd229cc14b8750807f00fc185870b13d60c2c324854f03a100fe01f830b03dd00fe0998267035a026c58d82f905a60c2c23187cd0ab600fc0f683bd0fea14145478470807f0c2c169803e81371c2c04d870884cf04cc0d6844505a628cc13386af050e1652133cb1b06161c240f7809b8616137c4f5809b0c8604c413387cc847b1dbc39d825f047a203214bc2d30a4a1dbc182829684cf100c13341ad835a217a143cb35010a118c3d341ad85a606b213dc4eb0a7906b60998525004606b43f4880f0ede09ec18282870b0a1ff44d484070b6616c42da85b70bc20e5c3d789b50886106c17c88090e1a11dc2438625088211f4254869a850f06b43b783050ea20a9c2c28942835b04cc3ab81ad007e07bc52d84df13d6191c32486090bc2153c23181d10ece1fdc0f682f904f6127c40587f509320d5c4e6867914e21ef20f7c7e50ec21f544f589a1071900fe0ca89e90c8616bc01f82af02622a3a0d6c75703de0acc3848a5b04f2129c2d184df013604c43b382870e0e285c0f68257035a11b438187bc85671f943a387d509be04c404d41ef8eae06544f486430b5e07bc38c827b055f29ec54c82b8852f09ec28489ed137216720f7c9db0c2a1d02099c13303de204440784c10f2e0b74181876f04f6161443741ef82660c0c15787930cd61e5426f84c113d2191c32185e10a960c643a18a290a4e27c416685530a021e444058a3b03461e040f781f309a60a5a157ca1314660b740998303111a27aa099c02314aa150c15787e90f2e20443b7830512de260417f82fd084a108c4bf84a10c4e13fc09942af94aa1d5c509870b09be13044f585ad0c8613dc2d7854b0c42217a143c7670ac61c020ccc4610f8500fe0cc803e84cf1424167423784f61892115c2571346097210fc96d0437269429a823684170bdc56341e98e621d2c3b3825f0e0d07462a686ae836f118c380419d8a06186a0cac4df14c10496398819d0e01028e24b870d0f5e1f1410583a9032611fc1a1848d101101ee231874a807f26a438c402389e201ec01f881300461ed413a84d704e6143429c844501232b0c387403f80f6008c387803f14f210ec558812509ae286a01fc0a30e1e10ec21e807b004616442218415156221540488237007e09b40ca870a8123031c048419584ce1ad417c82f70e121c8c42f40a380f629e40ca870f087601ec0118ab101460eec0db853e81471c3c21d8023156221540ca870b00f604943b98127087610f456c82f90436028c01084eb0a2e0d4a0cac70f087601ec0118443156214340ca8a5d0a7606de13684b30f0d0656387843b004601ec2218ab110aa1dcc209870b024e10f4051812584da00fe3c380a7007d028e16684c305ee099c10d885f0d6a28e434f819903d213842e489fd08ee1924257887f0ff902462218091017a0074356407b8b22150c58b85910046150c569870b0e1e028c50a819505d2245c12b812506aa0fa403d419589be13744064125882a0e4c21d83b3077221543c3812504da088414a82e311fd028e06780c7122e112403dc39307861e1c1364075916e11ac413402380ea008c2c8870f0a1a266c1c988e90e1e1c2c12f896b13f21ad203ac5911042008e35580a30a1a18ac03d85910e1e1dcc0118287082a14e425884d712d601d44a88aeb0d9205ca011c07b01461c3c385850d0c5610ec2c88195004614e44988afc804710ec387870b02e62bcc28880230b8e246421c8b1f15f2016c51681b704be1c0c35a41958e1e276405388cb1459028e27885910a86245c2c8807b01461c3c1c9870b0a860654474825f0d6a029c27689b70e22087c4b54195882a1c2c2a1843b12322be44b640a38a862b4a03dc50d0b2201ec4b588e880f7143403d80a314be2ae4252870f124227e40f687030b2607440db40a3894a2b8c52f80210c5610ec03883eb01220d8c051870e80f7143403d8691032a25ac4a3419580f614342c8819505fd01ee286859100f608ac48b81f1087610f422484d90e1e1e0c1168847083a02340ed82b310aa0fb2115c07b0a1a16440cac2bf026a1454579870f068a268c48886b480f714342c8891700f61434387885f08920b544a38ac3127101ee21d82fd055e036c146813f00f601c411584b1032a1c3a157c50d0b22245c17e843b087a278c224870f07860fdc00882af03420a524f1c2fd087601c4224813f011a22ac00c83ec92d71f5c132870a9273) (ReplayFast.packedGroup 6 0x28c3d64093900e024c04acac301c5024e4ee89b30ed9008e00e800100b20b8417e87c1089a21d4403852b0c620ff458e8737012a2b0c01140598e120164000845108ae024a02cc01d0002016422b84510f4211242a18a530147245c0428b5c80b3016400e800109b2114422b870f0fba065428187270fb2294c18a85f480b3007417e82e100b2025622486b280b30b8400e82fd0002150c47f870f15862a744a3845714a6097c53a401d803a000201fc05114310076384805913860b8402c803f012a007439780a30f4a130c1f886e70389028e02c8095007e0074397825f05c21d9413b82a7061a0cdc2e085bf0b36167c4ce87cb136a0bdc37f86010fdd007633d8b57063e1f044d1820d014603540e987a50dfe00742498aff07e2132204ac44d00b203c439b8803012a1db2078c059007e113418f8b570d121f0407180d585ee03c202cc0590e11028e26a819480b3294c22b82e1007e137c228870f0146137c02c40a38ebe1c9c33b813c80b3097c09e875e807f00fc05187490f121f7c170813100b1028e01f8a5302261c2430584df0e461c3c22887a101461c9c06a864706361d7a089c7090c1600fc391870f0726114439389f9012502160f18a0280b301643b2403f8e1200fc042845710ea113417087ad100a1c8c1f887370f821db418282a702260cc406a85bd095616bc15b41138b4a17f423a8427054503562ec84c307e227e41c783a7010217840f684d7159e090c12b8966810b00fc22b88750f822b0c0428723089a2012042c44d0e6d016618282a7128500fe384870f05f600fc1c989b508ae21d402c840f085e177c2e7844d07fa17ec23a83e9163a1e1c39b4059889a1f4201fc457007e21d44e182e10e460fc43eb844d010a099439b839f09da27d44198493107900fe22687ac803b1e14537801c804701643c788070e0a1d34343880504f2079c28184c1040e14bc31c8637060617842e7840f0fa200fc39b80a709da03543ff8023008206cc0c6403f8c6a00fc262405980b20bb417786e88127024c3ed410d84b61bea078c9f903f61832071c31f014e268c106899703a62bfc3604095854e0b8412f830d035e0cbc2d08a2481271bd43a282df0ebd007e3a4872f003e1d9201fc497007d01663a982eb0e29007604980950b72007402c833e814708643ef409b908a25ec0a388888123298c1ea407b862a1c5a01fc62f0ffd008e268807a803f0a9c2ae40018d5600fc000809101360bd439f873b101e097c00f893b157a1c34136899f0ede0b940518926803f000401f809b01220bd439f873b003e135456d89b5101e138412f87e90fa61a340118135026e2a540c980e30e1a09b41728201021a166430f869b084e125c450819f02da07ec08b40e383261cfc39d811d10121dbc28285d51019026e000803f0122026c105870d101e09943a8876f04ee0a9c27d873b03ca0c342708113014706bc406409b800200fc00f809101361c3440782650ea20b8426a80a30fa603c4071870f0726180c13684fc8147000401f801f0122026c386880f04ca13544da8443057e1c3c1c986030e7609b44a5830d0edd026e3fe875105c20bdc4da87d301e21dbc071881504ee026a048c001007e008c051809103321c3427d873b03ca204417884cb101e097451486390b2e17841078a4f0102064c092419980021fa401f801f0146024409b8135024e1ff4408870d05e2132c346880f1452066431c8631045617842f78441095213cc24b819f11210496386873b04b62044407854304da0d241018405092e0a2428e409180022044051870d0996007c3f4803f0ea21ff420384610f860244092880e812312b404841258726204438684cb13a618e42cb82f10456122451a8a4f010220240c984d10082111c3e983c706861042051c001102200fc0518751023a0bcc39f88090e76131c27f82e90a5218e42f0880f0cc22032051c0010fd21ff43b784071022203c2608479068d007e00087e9007e008c3fe8407024a007c0ce80a30ffa148c3d783910f8a1c3417284fb101e1c34132873b04da206428f40a3901e049c051419d824a00fc000880f00461fa400f870d04ca0b943e287af0ffa0e4420385230146049c0ce8535142220dc27d826c833b203c3868265058e1cec13688170a3d028e386826505ca1ebc3fe83910986246c2f985d90b2e178426684ab01461a6a00fc7fd080e203c3d782f709ae14fc3b78445003e1d4449d811d0e7e049c404873b123617cc30484951019007e0f8876f0ffa0b8415382c903e21dbc13b85230f5e1a340938135026e181c48d81930be2167c50782811012037c00f8029069a107a092c001007e1ff440787af0fd21124092870d0f8a150c1328b12824b2044203880f0986150c40d82e912f60bcc3a88091868e1dba03dc34f0f9d0006529803f012201ec17a873f024a09b4371819d136a06dc39486f705ca00045658193035906de39f81b7058a0c0c4f586470b36118c0e841d7816a11ec2aa41d18e621c043b389bb0fed06de54a8463036e064c39882e5035b04344408738833b049401f807b01220bd439f86e304da07f435782e5106602143b94125807e024403d82f50e7e047409284630e521f8427187e2824b1cc43fa84e30fed01ee03d8747007e02443f2819d0e8e148417b81f10ec209dc0d687c90f3a)))) (q (q (q (ReplayFast.packedGroup 6 0x1140218159008e06720d2c167002e03d422181a4843f083c0b3801d0645083e1818043008a05cc0ac816700a6014400c805500ae083c07686550476088c10f82748447015c11182f715b22be4051423b82b2059c170865b00a6014402a80570cba140c30d865e8447056432d816700a2005c047865104ca28b2107c043008a05cc0ac865b02ce014400b80551276023c328827504ca083c17a80ab0cb9087e52f8ad915f2086a00ac0150ca505660ac805300a216320acc14f008601140ac421584860726000806a8367085445a41a581de087a0b3c1670c9d02560f68229045e091c04a41678c9a118c325415982720da200ac05100aa08cc12f8014821f09b4245800c821b043439540fb810a2ab2078c627054102ae1748271147d025e06d8a8a81270c5c3ad407f80f62412039c07300fd0226136800c80d71b5c36586dc80d30c442e1406187ae0032027c5a904cd0056139800d91d20604001c00311d100261d88444800b007434b400382ce228c11e814f001a25740918015118a035c0018863008602fc0d28169000a01944ac894f12aa0e144a980690bae160c07c804e80070054462800d12ba048c0b388a3047a000c215895500920dfc0028b73050602bc000844d08aa257c00484150809000e04b8015001a25740a7800307120e141bf81b28007059c4518015118a035c006895d024608f40a7800300ca0f64057895907a215542b4857d01f60424027c515126d000e00a81671146231406b814f009201444aa83d3000615fc14f85e9126d000e2b585cb167e000c1b3822310710056006895d002a220c59c895e802b058c431801512b20f444358165129e00344ae812302ce228c11e814f020e034c005895500920dfc0028b7310722cfc2b485730afa03e449b88130126102c5ba401582ca253c0b18863001a25740918167114608f40668389002a0194494824d04761992006c1671146053c213800d118a058c0b28863009e046c09088830b9a141c2bd857f12b2157c2b5806b00c220e2035c883129e228c0a7806701622cfc4a28159079608cc49483fb073a022411c801c809f2aac01f800d118a059c4518427021600f411e810f00d6061c0198577168602bc41c840b12b200ac078400d82ce228c213814f001a25640b388a301ae02942bd8571019a049c2168aab168602ac441804f12be2b940dec3b1070d00362138473001901ae026816502ce228c213810b029e043c0de806b01fe160c2f68b43154e10da0dec10f006a247c0e481bd12c224a4023809d12b20a8e2398000821f05944a7816310c6059c4518427047a220c069850712b203340878065002a24a4126823b0ccd0a7e0b388a30212053c21580fa847b00e4474422392b22bec4a940ab81561012087c88306ca0e241c1837d12ba254c5728955021e0cec1e9842506b2174c2b880e7047a075e13e801c82cf075c43181150302061c0b3888302c223140a780af018a033441c840512b20f445a084e70aaa257c4a9839d088a15a420584130ae625740878a8883af045458c41678c3a231406c811512be2b0455d841912ba04044a9814f02ce0dc44318187168603144ac883907a20e8423981d680c30184055caf912bd01c606d8071015624d409f419f90d6067a0d6c453057905660ac829f0bba2cba04ac1ad012a088a115c22b0b990a861f3884907bd0a5e3d282970f450a660b2893a852f11443d0428793ae046c149407b956601ec38d83050e410a06185875484f31b843994245817a091411641e38c060c92095c12b0d8907460f181d083df0c7c10689a3126a2c92060c8db0181057e0fd81ee82af09e40ab815f10a109e636688b68447088c43042678212099a13bc83102ed099e0e088f284bb2aac24e42558f6a09d2128c01d0301090e22b845b0ce108f620680e881df006402980ee84730d6c14a422b94da0f220f3c2990536079a10cc4190762112a10bc3131209083e38988de81c7038c47542078212044444c4201925e222c45441d191fe074443e41af88ce06ba0c6c18d11bd07f61d683c511dd07de3c588fa83cb079447f41ef8d5204dc01441e986ee0dbc4c641e7853e24aa0f2caa31181078e20e81c483a3050c46041c591fe20bc0a3887c836706cc4ac41b7846a253c494823b10c506ce4aa886312a615b446241af915a24cc4b4895f0b7621b20d6c0c7012a230a0a2c3a107e5038e41181451165016607188fa8047016401140f188e603c20cfc3d10aa9049636a830b0249067642d88d9113623c42dd88e6832b11cc4724193832a064c4c78373130900c6483882b006224320c6c18d1161044e08988f8832b0dd40ca4199878209420cac36f06ee26220c9c37106f2261a02cc05908e620ac0a3887880470f34011418d828621c209ec941004501ee185807a824b08e437841139172050c43b40f186ea1562071c47311f103560fd8ab8814707c426b86d310f612f204ac0c7042e0eba049c05b12e9016601183e9144214d423988fa8047243c29a88f8803b000402c801d0db5007e12f893e803b0074000805900461fcc295863107fa1f7c17087c1003e1e241d58b1d03ce1cbc37f8ac30125007e02c801d00021f0401187f30fe2024c04a801e81271fc42a1844901461e92011c01d0002016401187c1089a201c295863d0a9e150c40280930892) (ReplayFast.packedGroup 6 0x41c218801301cd00960dd80250242004200dc00b011204cc355800b12f202244538027110a034c0838013003600a40dd810b0866179c2b880e904fa08c447f40298d56004c00589790112229c0138885020e00b433e401b8d56004c00589790112229c0138885020e00b401e809f12c6002c4bc8089114e009c4428107004a25c452484330bca179c2bc857110e60aa42ab4013801625e404488a7004e22140698107009a0dd41b8837906d605744bb897112fa25cc0be805112c6004c07e85810b56006c51782ac8037176c1da83b10135004e04488a7053a056c496400b8112229c013888501a6041c085800b118e010c47f801301ce2d34452401381ae25dc04488a70016231c0a9804300d623fc0148027110a15bc2ba85790b9a10ac22b897306fe006c00986bc80870224453800b118e054c08580d712ee009c44280d3020e23fc014801d01ce1174043856f0aea10ac2b2857912e60dfc00d896301f20a744b7892d02d201140cf886480530224453800b118e054c08580d712ee009c442827d079208ac2ba842b12e60dfc00d82928017042c06b8977004e221404488a70052053c47f816302ca21944b780b5001625cc1bf8067003a09f41e4856f0aea15e44e7804280cf009c4428089114e035c4bb8029021623fc0b18865016a002c4b9837f02ca25bc0a780d3020e039c04385750536010e00d8962805323fc5a2810b01ae25dc04488a7004e2214069810710ca188c05a800b07a225cc47f897b024627040c288411482032c0338b3f02f615a42b384130ae6157c4b880e90bfe0dbc1d0827d156a080a00dc089114e009c4428107005a00f400d851b001a25f405d8377143d004e13e8089114e009c4428107005a00f44b18a2f0052003405d81cb0c66004c1bb8971008625f2085c40b022a25ea06bc3d911fd009e47f811f11fe02244538145118e05fc05780cb017e0314006886510820544015818f12f2042c1ba819107960f3c4b9836112e2009c2bd857f0abe15ac58085ff04b22c52013c145118e05fc05788ff0196003405f8865018a2104015818f12f20dd40c883cb00ba0f3c4b9835f004e0224453815100b6035c052819d162a184c11981b51259067647f817f018a21040a288c7015e032c00680bf10ca00ac0c7897906ea06441e583cf12e60d844b883a100ba0d7c19c8089114e05442b485c503f210bc0e441918112229c0a880d7165215a42be8491042607340df897312fa1c44496418f91fe05fc02e8421050505fe58588fe828b25ec06d88ff158225e415188ff01b62b04044813311fe046c0bf80bf10ca15dc20c897116a6210404488a701b62b044bc810b081602c423983d10289047e5a18976822b1edc22341038712047a044c08911fd020e1c1808281d70f6c4b940d9837a2922044c115020618a4463808901b2221445284f08113031408a8186806f07fc044402592c6071c0128922802f005c4f7402592c607040e581cf125a251c4be8037004a03aa0bdc37f0505012614589d4807f012401f8895158621a2075cad5152600dc075829282bb0dac1b88973067a25c2014c1d90051056e19e835d070213940c88341097901160e9802880870e1402181a90d320774013818f008a227c2ed415591b609d2080c06b0d5605540c0810100e905560c0806b158a055a080c10102ba094c05f815b02aa054c426415b90a6056c4474171861e1dba0b3c50f0521000e3078002821f150c08740ad82f605d405f80ac82bf023c2324159899e10645b141398e3a1c8422b871e8113099404440ef803227e2076c47311c50276477847311d9024652989c2811f00742784065918214d445e405784f2022202ac7d100aa1b3c3e384570001015623787c680a7097c00640038006057a028c003013901260018090808f000c1f6404580062dca021c00303c100fe00182108067000c01940298006255a00dc0030c210066001860c802f000c1ca4015800600a2008c00300c9001e0ca88e2800705640e480430092000c1f08159042a19ec22a867280070564001865900a6015402880570cbe115c0e440038006014c0288007030e014c0288043008a015402b801102e1001e0b38003000e2a5c00e828504fe0bd422180ef1455001e0ac805300a2015402b8007002a196c008801a802b001c00a8019002e04fc00dc00315c100560288057000e000c1f4815902ce014c023804300aa197432f86570982137c16e831d06aa128c329400780a2000c023804300aa150c00a893504ea0934003401580a2015c1ff801b0a86059c54b8159003a0c0432d8ac30029006e001816700a6014402380190086015401f854302fa03b449a89ab04de001e00682350cc619a2001c05300a20124021805500ae001c04783ff152e0e4c09c89b707ce004415f82730036150c0018917083a1b4c08786e308a209e20bec1d1122d006e0288055152e015c1ff83930092001c09c89b700a6059c0088273057e010c1f3877d003a006400d8adb146e26d457c83b101de2b2c36982930a32121209cc139000d023e003805300a205f2003c03f002e059c0ce80f5011e083c0ac8051008e0064021804500aa015c1ff8a970a8625b40f28a8305fe280448a8ac3075a09cc003419d8da2023e0b38051002e015410f8a9709aa069458d89b10a7e023c13a821b0512)) (q (ReplayFast.packedGroup 6 0xe03782f7009e005401484d708ca057c278870f000224d408e8003012201ac0b7850d0b92097c27084bf00322b3c34e84f507d206541f0809f0c4e277c50e8297089a1ea200cc01508ca0004035804f0122097c278806f05ee057c28689350606000c01481350e1e07c409384d70c32187c2c3854f066a0a941498b6701be06840cd81490032020425e822d000e033c139406f802a00a409d800102be0be403d832109e2290c048806b05a60c1c54e88f6809f12940af401580de005426b850f0a750056014806f00ea035404a80dd01de1194000804f167604642148073002a027204ac46500ea013c53e870e80eb119403a808f89da1c3a03ac029063e135c037853b1516036c515808e80df0be40af404f809e0be4037404f809e01be0478180809f00a40c0816501aa011401c828716b100a626b802903022aac01c84f1003a0be4027806f050e135c0148aab00720604278801d05f2013c0378a5916120a4a037c2b113fe00cc52c404f80520604278801d094a143c014818109e2007417c82930052046c0c380bf09ae0604278801d05f22a74584822d03e621ec3698b4304160f8c1908aeb015900a6278815f00ea135c58d82f9094a24ec03780a904360c8419180950002013c26b88d309da00a2054c06f12760be458d84d706420c8c57581ed012a26bc0b9822d0342092c1d7824480df129417c8b1b00ea02a45758105043600040bb806f01ea013a054c17508c901d6278850d094a297c52e827b003a03cc17b8075044206b403a80a903020c8c52b821680eb0604191808900e902e6409825480970c8c02540b583c60c8a058c9bd12b5028e28a82928127241403d80a71192017c36040898d8e1afc1848092810f0a0440e403b84da014a011c68f011100561938058800f001c25c8a21107614d400a803b058605bc164401595d620ec003801d029e288429a805902e6036c287809d01461cfc00d81370522021c0cd81a1002a0ce401189df065a03b442c40a3944220ec0038179096e14c4051823f0641028e00381790146092419040a39076001c287814f144220ec29a885908e60e6201dc03b01b6001c0b7816b0d6d00ee0038a21107614d4018804f007602f44da8b0d02ea092c190403b9076001c0bb81730642091c287803a809f016408980b1028611cc45d403b944220ec29a8059013a2bac196818c800f001c01d832300e500ee510883b0a6a001c09d8031158a0c0c0ab86be800f12e4510883b0a6a0b0c510883b0a6a20ec02c8325048e143c04e832d000d00c641d81f708e604f2011c00302f205cc160873f10762884298801b014608bc531801d04fa008c54684190516102c2858193013a07f401d81c3006211cc42b88d5112e20a4580804e80371cfc00d80b3814a1b8a00dc73f04da000c00bc4f911bd000e0c0801d002e000c53581650509005e13f816501c9000e0018181003a0594164801b097605a425c83e30e1d000e0c0801d007207ec49a8003034e059a001c181003a0b0c00d8935058a12ec25c860f07ca07ec0018017007214c40ac834d0a16121200bc117088a0d2c00b402f89da00ba058c47310f102963eb825b00d5006e0668b43003501ae526806a813f077c4e3409b90760002044c2ff0011004e46b84288017002c132801280f312c425a4061910e210c0a38008806b00d4051809b0a2a150c0068079001100d60f882c3011207c4113809f059201840518543107600d40e286aa813f279404f80a30a86211a04fc1f101132cc416440618146022403085430a3901860f8809f019a0184161409f91fa026e0f8889f01461122044caa1044e077459640878e7e0d6a03cc32d12d101ce480890280e31efc22687b880d71cdc226872e80cf01c437240618b1e0b22028c26d00c101360268539096612c429e82f513620c8c48b80fb0e1d013648b8181163614e44d8853d05ea00e457f80851306264403d845f0249012e3618100808b058c0c040438a4a08da01ec269021900be03e8072805b089c37c4029805e0322013c83f05b6290a012c1e70401006e2f48292802704ac36c878c80171ae409881290d75002647f80130012219405989470162210405a8977015e002c04488a7004e2214099862312f62d1c10e89ff01b228bc11540098026012c057800b12f20224453802700122dbc0378ac5017a231c0a7813312f60ee45b28977149211cc56440098026002c04488a7004e221442080b912ee04cc0c0814f02c6231c452897b08ba102c0048a488027002c4bc801b002611cc4bb4013804a006c00589790112229c013888501a6041c0998623014a23fc4bd857b0b06033406c85710bda004c21a40258036002c4bc847312ee00941b2836b01d60b5a012c00b12f2006c2398977018625ec47f80890266229c0138885020e00b401e8029081629241c183b10106009416b8b51067215241e582d912e500a60058979003611cc4bb802900f225ec47f80890266010c1e583db07ba25cc022836712e20ec40784045801602240998979114e009c442810715dd010e01388850112229c0708a81118e22940a9845c8053002c4bc801b08e625dc06188ff011204cc4538027110a034c083802d007a053c052857b0afe15c40098633004a25c4524855703ae039a012c3830049004e00589790112229c013888501a6) (ReplayFast.packedGroup 6 0x3a40c5814d0902120c05b8b3c801f060400e827d005a0ba400480590036102c1ce809703fe0bcc4d387ff08ee13fc51886370c6218ec31e83fd0b12153c3ef878f005a0ba434186870eda021c4fd89a900860ccc198806d03d604b420482ab001e15142b0856f01d2053405b808a812f00ac3824017805607fc0168a51002a025c00b402b83fe2014132802a812f07fc4028265001a265c01682e70bee02ac31e800b0a9e1db459d83370536227204ac01b122d00ae503800c804f01c458580cb019a144404a8aeb0a2a10540628417077e19d414b8027138a1d72013c0bf019603341bd80c5015e19d400683bf108a27144568991132a25a40158801004e1ecc19580f703d207341968541093502564098b0a8127016456e801a8007000c087408f80060862041c003169101f600188aa80ef000c165407580061a92039c003141901c6001854280df000c17f406b80061d62032c0030ed5018e001876280bf000c39a405b80061cb202cc003088d015e00187dc80a3000c408404f80061dc2026c0030f2900f600187ec8063000c3f9402f80061c52016c003100d009e00187b08047000c37e402180061e6200dc00308910066001868e802f000c18040158006008a005c0031276119427d8543021e09b402b80150019001e001854300a1000e003815f05ea13c4001801b08c9001e00381810002000c52187d701221a1400c8765089a1db2003c00b000e00c40af804d0a1a2882005c06b02be001c00b8003001604ec032802111ce236c3f5402184ae057c003804d09e2005c001800b0132212c2998021157204ec013816d04ee00bc54f8b58804f000c0058099000e216c12b882d11361c3c013823302be001c02684f1002e000c0058099109614cc09d814f00420f2c27683f501422a2c1b1856901a21434484857d0426244a013c15f000e013427880170006002c04c884b0a6604ec0a783f90926029c27688e710b62a2c06e850f113623c414a85bb137e236200bc15f000e01340058017012e14cc47e40178e1e001c00184ed04da02cc473401588c600f2003c015001600b4298809709e2057c287802701b62a0c0188ab90006142c1488007088a2a3402f80170909001e278801502be002c016850f004e0a442858531012e036c54180311572000c4da8419090a018c02d8401000d00b6013800b002a036c5418ab902be000c01680b1052100b600a800b01b62a0c0138115083214ec4de862d027e01dc49e80311572000c28981ab15da20ec249807900f60c840528949123a00b441a82091299009e00584f1002a036c541803102be14dc29a8b33051a025c28e8027088a10642478a23000d009e278800b002a036c5418535166614740af8537012e0a340188443151a2bdc26780178762001a00ac015009e00c40af84f10006009c00b805911be0a3c3f5404f82be028c00ac00b00422ae409d815f000614dc29a804f00d601bc1c485150a220a544df80150c56104c200805b09090056038801501061ed40fa870280e30fe42148443087d01be027800b004201ac1a8813b0e1e029c1f0406b8062000c136807b06420294470404f8a6a002c09d809b0a6a002c0108ab90276000c02789e700d6147457685d10e1e2b5c4fb406b807e002c02789e7027605bc047800b157213940108b69049e10e4387404f801614dc027807d0a6a008455c813b120a09dc03d8065814e1c3a027c535001604ec482807b009e13b428e8429153e0e2c36080c30021013e29a800b0276000c2e880930e1d00c600580010275005e00187d704ca0242005c00b002e013c286800b002e012c027800302be13c42878291013e0ecc3f58030809f13c402781e4809700042324017802e00040254017802e000c005815f09e201944d280c702a9019600b800b09e214d4027896c802f002c001826d15d626bc22c400b80160034032800b09e2000c00b40658a6a239a005c00b00de13c400186ef00ca01cc5a381b30d2604c413c806b00ea002429b84f100061bbc2dc807080eb002c03784f100e6000c3778065036604c403582790d262d1c2dc853100e320143b4856309b613a44fa89c900e101ce037879b00de1e4c228878c80cb01bc032878d0f2611443cd406582be0134037806514a62012037c00b000601bc4608469117a0cb45a388b30a3213ba037c265000601bc039809c80df09942788003026201d2005c06f09e2002c00181e5012a2304098877f0e0901be00584f100de079404ac15f09e225b41468b1080df025404e400b80de02740058095800601ce37684510de5002e278821b02be01cc005806f04ca1e4c04e84f105ca11a4097866f0cda0984131821b029e057c4128183040a1de446689b505161a9c586850d01c6224c10388fb085e025204ec0030dd609943c6406f8016000c032806f00eb1c14001861700d501be278806b05a6086c0a7815f04c6099413086810cfe2014037812d00ea20940c182050f5623344da828b00aa2c3428680e308ae224c10388fb012b10c4320407582be01ce29a828d119d01be40f88b5040a0a34457406b80061c0413287f880cb26b4278400b80d6000c278800b00c901ae00184f1001622d403584f10a1e0cb4071406b83ca13c2027c00310c2031c427862b0c5a0aec00a851c80530074232401985a20c2c51340158172))) (q (q (ReplayFast.packedGroup 5 0xa34010803f013500860f6815f01361074047868b1476288a00cc18100d9002659c802700ad001e030803500ca0064010846500021cf40388009000e24d427c4007800e01f2010c4650016007200cc00900e201940308049054a00d404382d3009a0b4c468808700d600640af807500e617e448286470c920c842ec85e10a9e07b419a82571522089c11480210102136401583f115a211fc1d24065806a0184004807115d6019447a8087108e0b4c193806b120a090434a406588ca01845758035003a1cfc148835b04fa053c038889d11ea1a5446e810904ce169c2bc80ff010e0194231804e80db02241d140358122020c030811b030e02fc0578aab007200cc0c0814f04a2275c004807115d6025c01b803500da01e41904097801a0ca443340918106018408d8187017e2aac01c80330302275c0248227001201c401b8019036e093400140839556018408d8039006606044eb80830092089c01b800900320b0c39f81d4810709444df829080c30184232801d014628ac041406188ca007401c8aab05260ac42f489ff00660334515851300c1020e48b8093038901f641d8083122d017e48c808a80b709341f7800d036e154422b8724808f057c023807c80ab282c4e5820c80a711340074007800e1c3a01ac03514b20c82003ca0500e2245c00d851500e2022c1e5839d07260fdc1fa8047122e0edc1dc80b5029e00740038a770bd5001e18f8007155e014a01dc01b00ad00de232803700aa01c402d803b0005016e01d813880ab119418f8054806f0ad402a400580e2178a001c007000a00dc0014005926a001201bc005000e022c49a800108ae01c401b86de800f0014003809100be0004226805a812301c4043400785e6000c179800701160c0c34b8b5b147d00ee119803a81170244385400980e20022024c1db0091021e00482e909e1015e038891680ab01c400a404389e2000400e893509f609ac052800c805b114422b805680571dec3bb84510ee9005e188861a801f1ac4038802b08ca007413e800f005a005c38287df0002294448b8095122a0bcc02c842f134e010a015c00f0a1a005c382802b08ca007413e802d0fbe294404a805905e6269c2058042805701c4015404380861ffa015c917001f1ff401580870ffe1f7c0c0801d023a1e3c555802d0eda274402a880500e2269c00787ad06da2d72043c181003a09f401687df0eda00ac036878f13a2010a036c299126900ae38280710055010e3c7802d05d228c431e854f0c76162431883fd0c72181431b84c709fe11dc34186870eda021c4fd89a900860ccc198806d03d604b420481cb0556151c2a2856f0b16) (ReplayFast.packedGroup 4 0x214002400d955601140b2816100e200740018009001a217406683930bd2061c4c58013035d00360228161000b22244c988ad10da141c4c8400380b200040018007059a001421e84130876003400d83b70e1e0fdc0088ae7005a114422b85c90ebe13fc00b400d800a10ec209843d0232000400e814f00e2002400d800d02ca011401c8adf0066145431f8199078208e41cd805b0d45003621d811900e20024003800f00de00341e1870e801b0034037400f803a0bcc3cf85110182017a006c08d008d001600080710012107c3138005107601141f0870e800b0ec400d400380060144029803080070014003807108ca007426082cd0a5a18f42a7863107fa049c007844f089a1d943dd89a9003e1e2400182f3041a268c0f781d315fe1fac02e809507260152002c007000207240b88a09000900260038019057e002449a80288013001c5998009003201c428e8aeb057e037c166804b00e20084514800d08ae008c031803d04ca01a2006c02f009e00c41328025001a074c3888aff12150086093863b0b12052a00cc009000e2ccc0af827d051a01bc0ff801900e2279c03d8aeb0a3a26044b28925022206e4012892f0312065a00cc00700de07b4599815f00120a34038851d0032008408d816500ce01144eb8b06804301bc038891702be)) (q (ReplayFast.packedGroup 3 0xc038803b0012002c00a8ac3064201fa004c03b00ae001c232801d00020014038807d05120a341d883b7153e123c59681030a390016002800900e2000c4b64009800a000c038800915be0f642888140801301c40028465003a000c00482b113fe061c066851302810026232801d052a14740d8800903460972004c465006e000c003804300dd0016232801d0006001c00280c50e9e0022002c465003a00140068515052900362328003000e0894595803702ed002614a8225006e278403b400580e2024c48b400388ca01c40018005122e059456f8515117d001600280710006245a002c00300e200240b08045001a) (q (ReplayFast.packedGroup 1 0x22c2328001000a000c0388027000e264c2398b431321001e232801d000e000c03880050512009c08d851d051a016400d80411642061a001c465003a) (ReplayFast.packedGroup 0 0x9e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16682 : (runProg 6 (evenMask 217) (s16682,get4 s16682 0) p16682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h47 h64 h78 h91 h96 h109 h112 h120 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s16682 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5828 u109 109) u115 115) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1077,(R (R Z2082 u112 112) u120 120),Z3776⟩,⟨⟨Z228,(R Z7114 u46 46),Z228,Z228⟩,Z1309,Z2582,(R (R Z4635 u109 109) u120 120)⟩,⟨⟨(R Z540 u91 91),(R Z7455 u16 16),(R Z540 u91 91),(R Z540 u91 91)⟩,(R (R Z1552 u78 78) u96 96),(R u57 Z2952 57),(R (R Z5165 u109 109) u112 112)⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z7790 u64 64),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,(R u68 Z1854 68),Z3428,(R Z5544 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6781 u16 16),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1116,(R (R Z2187 u105 105) u122 122),Z3833⟩,⟨⟨Z306,Z7228,Z306,Z306⟩,(R Z1363 u59 59),(R u53 Z2722 53),(R (R Z4798 u78 78) u127 127)⟩,⟨⟨(R u68 Z589 68),Z7522,(R u68 Z589 68),(R u68 Z589 68)⟩,(R (R (R Z1601 u91 91) u96 96) u127 127),(R u57 (R u53 Z3116 53) 57),(R Z5234 u127 127)⟩,⟨Z901,Z1937,Z3572,(R (R Z5672 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z6847 u64 64),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1160,(R Z2320 u46 46),Z3881⟩,⟨⟨(R u68 Z366 68),(R (R Z7306 u16 16) u64 64),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1487,(R u53 Z2755 53),(R (R Z4965 u91 91) u127 127)⟩,⟨⟨Z657,Z7647,Z657,Z657⟩,(R u65 Z1698 65),(R (R Z3233 u59 59) u64 64),(R (R Z5320 u91 91) u112 112)⟩,⟨(R u4 Z978 4),Z1972,Z3617,(R (R Z5731 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6972,(R u68 Z172 68),(R u68 Z172 68)⟩,(R u32 Z1193 32),(R u47 Z2412 47),(R Z4120 u127 127)⟩,⟨⟨Z453,(R Z7425 u16 16),Z453,Z453⟩,(R u32 Z1512 32),(R u53 Z2810 53),(R Z5065 u109 109)⟩,⟨⟨Z732,(R Z7687 u64 64),Z732,Z732⟩,(R Z1814 u115 115),Z3375,(R (R (R Z5474 u91 91) u107 107) u112 112)⟩,⟨(R u68 Z1015 68),(R Z2025 u111 111),Z3710,(R (R Z5796 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5842 u112 112) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1093,(R u57 Z2097 57),Z3789⟩,⟨⟨Z250,(R (R Z7169 u46 46) u64 64),Z250,Z250⟩,Z1326,(R (R Z2607 u113 113) u122 122),(R (R Z4648 u109 109) u127 127)⟩,⟨⟨(R u4 Z554 4),(R (R Z7470 u16 16) u46 46),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u32 Z1556 32),(R u57 Z2956 57),(R (R Z5174 u112 112) u120 120)⟩,⟨⟨(R u1 Z814 1),Z7810,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u68 Z1862 68),Z3456,(R (R Z5558 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6787 u16 16),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1124,Z2198,Z3854⟩,⟨⟨Z328,(R Z7264 u64 64),Z328,Z328⟩,Z1396,(R u53 Z2728 53),(R (R (R Z4868 u78 78) u107 107) u109 109)⟩,⟨⟨Z602,(R Z7577 u64 64),Z602,Z602⟩,(R u32 Z1608 32),(R Z3180 u64 64),(R (R Z5278 u107 107) u112 112)⟩,⟨Z914,(R Z1949 u46 46),Z3585,(R (R Z5682 u109 109) u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z6902 u16 16),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1173,(R (R (R Z2398 u78 78) u109 109) u112 112),Z3886⟩,⟨⟨(R u68 Z373 68),(R Z7387 u64 64),(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R Z1498 u89 89) u125 125),(R u53 Z2760 53),(R Z5004 u109 109)⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z7652,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,Z1738,Z3321,(R (R Z5389 u107 107) u127 127)⟩,⟨(R u4 Z986 4),Z1976,Z3633,(R (R Z5754 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z7021 u64 64),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1211,(R u47 Z2416 47),(R Z4240 u120 120)⟩,⟨⟨Z464,(R (R Z7433 u16 16) u64 64),Z464,Z464⟩,(R u32 Z1516 32),(R u53 Z2820 53),(R Z5087 u127 127)⟩,⟨⟨Z739,(R (R Z7729 u46 46) u64 64),Z739,Z739⟩,(R u4 Z1825 4),Z3385,(R (R (R Z5484 u91 91) u109 109) u120 120)⟩,⟨(R u53 Z1038 53),Z2030,Z3727,(R (R (R Z5801 u107 107) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5852 u112 112) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1101,(R Z2161 u46 46),Z3806⟩,⟨⟨(R Z276 u78 78),(R Z7191 u16 16),(R Z276 u78 78),(R Z276 u78 78)⟩,(R (R Z1336 u89 89) u122 122),Z2623,(R (R Z4761 u78 78) u112 112)⟩,⟨⟨(R u4 Z566 4),(R (R Z7478 u16 16) u64 64),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u32 Z1560 32),(R u124 (R u123 Z3086 123) 124),(R Z5188 u120 120)⟩,⟨⟨(R u65 Z849 65),(R (R Z7839 u46 46) u64 64),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u53 Z1879 53),Z3501,(R Z5566 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z6805 u64 64),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1128,Z2253,Z3873⟩,⟨⟨(R u4 Z335 4),(R Z7295 u16 16),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u124 Z1436 124),(R u117 Z2737 117),(R (R (R Z4882 u78 78) u109 109) u127 127)⟩,⟨⟨Z609,(R Z7622 u64 64),Z609,Z609⟩,(R (R u32 (R Z1629 u16 16) 32) u64 64),Z3198,(R (R Z5285 u109 109) u112 112)⟩,⟨Z938,Z1961,Z3593,(R Z5703 u120 120)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z6917 u16 16),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1179,(R u47 Z2404 47),Z4052⟩,⟨⟨Z387,(R (R Z7410 u16 16) u64 64),Z387,Z387⟩,(R u32 Z1502 32),(R u117 Z2785 117),(R (R Z5021 u107 107) u109 109)⟩,⟨⟨Z716,(R Z7663 u46 46),Z716,Z716⟩,Z1760,Z3341,(R (R Z5402 u112 112) u127 127)⟩,⟨(R u68 Z999 68),(R u47 Z1986 47),Z3642,(R (R Z5767 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z7070 u16 16),(R u65 Z206 65),(R u65 Z206 65)⟩,(R (R Z1232 u96 96) u120 120),(R u47 Z2421 47),(R Z4520 u107 107)⟩,⟨⟨(R Z491 u78 78),(R (R Z7440 u16 16) u46 46),(R Z491 u78 78),(R Z491 u78 78)⟩,Z1520,(R Z2880 u64 64),Z5113⟩,⟨⟨Z752,(R Z7747 u64 64),Z752,Z752⟩,(R u4 Z1833 4),Z3413,(R (R Z5508 u91 91) u127 127)⟩,⟨(R u117 Z1058 117),Z2044,Z3737,(R (R (R Z5813 u107 107) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6489 u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1108,Z2180,Z3827⟩,⟨⟨Z290,(R Z7197 u16 16),Z290,Z290⟩,Z1346,Z2667,(R (R Z4777 u78 78) u112 112)⟩,⟨⟨(R u68 Z581 68),(R (R Z7488 u16 16) u64 64),(R u68 Z581 68),(R u68 Z581 68)⟩,Z1564,(R u124 Z3096 124),(R (R Z5215 u91 91) u112 112)⟩,⟨Z888,(R u117 Z1909 117),Z3534,Z5575⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z6828 u64 64),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1137,(R Z2268 u60 60),Z3877⟩,⟨⟨(R u4 Z347 4),(R Z7301 u16 16),(R u4 Z347 4),(R u4 Z347 4)⟩,Z1470,(R u117 Z2745 117),Z4907⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z7643,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,Z1659,(R (R Z3205 u122 122) u125 125),(R (R Z5294 u112 112) u120 120)⟩,⟨(R (R Z968 u91 91) u115 115),Z1965,Z3613,(R (R Z5721 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z6941 u16 16),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1183,(R u47 Z2408 47),(R Z4088 u107 107)⟩,⟨⟨(R u65 Z415 65),(R (R Z7419 u16 16) u46 46),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1507,(R u117 Z2789 117),(R (R Z5032 u109 109) u120 120)⟩,⟨⟨Z722,(R Z7677 u64 64),Z722,Z722⟩,Z1787,Z3355,(R Z5429 u91 91)⟩,⟨(R u68 Z1008 68),Z2009,Z3675,(R (R (R Z5791 u107 107) u109 109) u115 115)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z7077 u16 16),(R u65 Z214 65),(R u65 Z214 65)⟩,(R u57 Z1242 57),(R u57 (R u53 Z2518 53) 57),(R (R Z4618 u107 107) u127 127)⟩,⟨⟨Z514,(R Z7447 u16 16),Z514,Z514⟩,Z1544,(R u57 Z2927 57),(R Z5159 u107 107)⟩,⟨⟨(R Z756 u111 111),(R Z7762 u64 64),(R Z756 u111 111),(R Z756 u111 111)⟩,(R u4 Z1838 4),Z3422,(R Z5528 u120 120)⟩,⟨(R u117 Z1065 117),(R (R Z2077 u112 112) u120 120),Z3756,(R (R (R Z5819 u109 109) u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5831 u109 109) u115 115) u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1087,(R u57 Z2086 57),Z3778⟩,⟨⟨Z242,(R Z7117 u64 64),Z242,Z242⟩,Z1310,Z2585,(R (R Z4645 u109 109) u127 127)⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z7456 u16 16),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,Z1553,(R u57 Z2953 57),(R (R Z5168 u109 109) u120 120)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z7793 u46 46) u64 64),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,(R u68 Z1857 68),Z3430,(R Z5547 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6782 u16 16),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1118,(R u47 Z2190 47),Z3835⟩,⟨⟨Z316,(R Z7237 u64 64),Z316,Z316⟩,(R Z1364 u59 59),(R u53 Z2724 53),(R Z4824 u78 78)⟩,⟨⟨(R u68 Z590 68),(R Z7530 u64 64),(R u68 Z590 68),(R u68 Z590 68)⟩,(R (R (R Z1602 u91 91) u96 96) u127 127),(R u57 (R u53 Z3122 53) 57),(R Z5259 u107 107)⟩,⟨Z908,(R Z1945 u46 46),Z3575,(R (R Z5673 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z6873 u64 64),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1162,Z2391,Z3882⟩,⟨⟨(R u68 Z367 68),Z7333,(R u68 Z367 68),(R u68 Z367 68)⟩,(R (R Z1495 u89 89) u125 125),(R u53 Z2756 53),(R Z4972 u112 112)⟩,⟨⟨Z658,(R Z7648 u46 46),Z658,Z658⟩,Z1712,(R (R (R (R Z3314 u96 96) u112 112) u120 120) u127 127),(R Z5333 u112 112)⟩,⟨(R u4 Z980 4),Z1973,Z3619,(R (R Z5737 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z6981 u64 64),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u32 Z1196 32),(R u47 Z2413 47),Z4124⟩,⟨⟨Z459,(R Z7428 u16 16),Z459,Z459⟩,(R u32 Z1513 32),(R u53 Z2817 53),(R Z5066 u112 112)⟩,⟨⟨Z733,(R Z7696 u64 64),Z733,Z733⟩,(R (R Z1815 u107 107) u115 115),Z3376,(R (R Z5479 u91 91) u107 107)⟩,⟨(R u68 Z1016 68),(R Z2027 u111 111),Z3713,(R (R (R Z5797 u107 107) u112 112) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5843 u112 112) u115 115) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1097,Z2136,Z3799⟩,⟨⟨Z251,(R Z7172 u64 64),Z251,Z251⟩,Z1328,(R (R Z2608 u113 113) u122 122),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R u4 Z555 4),(R (R Z7473 u16 16) u64 64),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u32 Z1557 32),(R u124 (R u123 Z3083 123) 124),(R Z5176 u112 112)⟩,⟨⟨(R u1 Z817 1),(R (R Z7814 u46 46) u64 64),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u68 Z1863 68),Z3488,(R (R Z5559 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z6788 u16 16),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1125,(R u47 Z2207 47),Z3861⟩,⟨⟨Z329,(R Z7282 u64 64),Z329,Z329⟩,(R u32 Z1400 32),(R u53 Z2729 53),(R (R (R Z4869 u78 78) u107 107) u112 112)⟩,⟨⟨Z603,(R Z7587 u64 64),Z603,Z603⟩,(R u32 Z1611 32),(R (R Z3181 u46 46) u64 64),(R (R Z5281 u107 107) u120 120)⟩,⟨Z916,(R Z1950 u46 46),Z3586,(R (R Z5683 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z6904,(R u4 Z154 4),(R u4 Z154 4)⟩,Z1175,(R (R Z2400 u78 78) u112 112),(R (R Z4016 u78 78) u107 107)⟩,⟨⟨(R u68 Z377 68),(R Z7397 u64 64),(R u68 Z377 68),(R u68 Z377 68)⟩,(R (R Z1499 u89 89) u125 125),(R u53 Z2762 53),(R Z5005 u112 112)⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z7656 u46 46),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,Z1744,Z3331,(R (R Z5390 u109 109) u112 112)⟩,⟨(R u4 Z987 4),Z1977,Z3635,(R (R Z5760 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z7026 u64 64),(R u1 Z186 1),(R u1 Z186 1)⟩,(R Z1229 u96 96),(R u47 Z2417 47),(R Z4396 u112 112)⟩,⟨⟨Z476,(R Z7434 u16 16),Z476,Z476⟩,Z1517,(R u53 Z2821 53),(R Z5107 u109 109)⟩,⟨⟨Z742,Z7733,Z742,Z742⟩,(R u4 Z1827 4),Z3386,(R (R Z5486 u91 91) u109 109)⟩,⟨(R u53 Z1041 53),Z2032,Z3729,(R (R Z5806 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5865 u115 115) u120 120) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1102,Z2173,Z3809⟩,⟨⟨(R Z279 u78 78),(R Z7192 u16 16),(R Z279 u78 78),(R Z279 u78 78)⟩,(R (R Z1337 u89 89) u122 122),(R Z2634 u59 59),(R (R Z4764 u78 78) u120 120)⟩,⟨⟨(R u68 Z574 68),(R (R Z7479 u16 16) u46 46),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u32 Z1561 32),(R u124 (R u123 Z3087 123) 124),(R (R Z5189 u120 120) u127 127)⟩,⟨⟨Z864,(R (R Z7845 u46 46) u64 64),Z864,Z864⟩,(R u117 Z1900 117),Z3503,(R (R Z5568 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z6819,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1129,Z2264,Z3874⟩,⟨⟨(R u4 Z340 4),(R Z7296 u16 16),(R u4 Z340 4),(R u4 Z340 4)⟩,(R (R Z1441 u91 91) u96 96),(R u117 Z2740 117),(R (R Z4887 u78 78) u112 112)⟩,⟨⟨Z621,(R (R Z7629 u46 46) u64 64),Z621,Z621⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z3199,(R (R Z5288 u109 109) u120 120)⟩,⟨Z944,Z1962,Z3594,(R (R Z5704 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z6923,(R u68 Z161 68),(R u68 Z161 68)⟩,Z1180,(R u47 Z2405 47),Z4056⟩,⟨⟨(R u1 Z389 1),(R Z7412 u16 16),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u32 Z1503 32),(R u117 Z2786 117),(R (R Z5022 u107 107) u112 112)⟩,⟨⟨(R u47 Z718 47),(R Z7666 u64 64),(R u47 Z718 47),(R u47 Z718 47)⟩,Z1761,Z3351,(R Z5417 u127 127)⟩,⟨(R u68 Z1002 68),(R u47 Z1995 47),Z3644,(R (R Z5773 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z7072 u16 16),(R u65 Z207 65),(R u65 Z207 65)⟩,(R (R Z1233 u96 96) u120 120),(R u47 Z2459 47),(R Z4552 u127 127)⟩,⟨⟨(R Z492 u78 78),(R Z7442 u16 16),(R Z492 u78 78),(R Z492 u78 78)⟩,Z1531,(R Z2881 u64 64),(R Z5114 u127 127)⟩,⟨⟨(R Z753 u111 111),(R Z7753 u64 64),(R Z753 u111 111),(R Z753 u111 111)⟩,(R u4 Z1834 4),Z3415,Z5521⟩,⟨(R u117 Z1059 117),Z2052,Z3738,(R (R Z5816 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6697 u46 46) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1113,(R Z2184 u105 105),Z3829⟩,⟨⟨Z302,(R (R Z7198 u16 16) u46 46),Z302,Z302⟩,Z1347,(R Z2692 u60 60),(R (R Z4783 u78 78) u127 127)⟩,⟨⟨(R u68 Z583 68),Z7502,(R u68 Z583 68),(R u68 Z583 68)⟩,Z1566,(R u124 Z3098 124),(R (R Z5221 u91 91) u127 127)⟩,⟨Z895,(R u117 Z1913 117),Z3540,(R (R Z5583 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z6839,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1146,(R u124 Z2282 124),Z3878⟩,⟨⟨(R u4 Z353 4),(R Z7302 u16 16),(R u4 Z353 4),(R u4 Z353 4)⟩,Z1471,(R u117 Z2751 117),(R Z4913 u109 109)⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z7644,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,(R u1 Z1663 1),(R (R Z3206 u122 122) u125 125),(R (R Z5297 u112 112) u127 127)⟩,⟨Z970,Z1966,Z3614,(R (R Z5724 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z6942 u16 16) u46 46),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u32 Z1184 32),(R u47 Z2409 47),(R Z4108 u120 120)⟩,⟨⟨(R u65 Z418 65),(R Z7421 u16 16),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1508,Z2806,(R (R Z5035 u109 109) u127 127)⟩,⟨⟨(R u47 Z723 47),(R Z7678 u46 46),(R u47 Z723 47),(R u47 Z723 47)⟩,Z1789,Z3357,(R (R Z5430 u91 91) u127 127)⟩,⟨(R u68 Z1010 68),Z2010,Z3689,(R (R (R Z5792 u107 107) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z7078 u16 16) u46 46),(R u65 Z218 65),(R u65 Z218 65)⟩,(R u57 Z1248 57),Z2560,(R (R Z4620 u107 107) u127 127)⟩,⟨⟨Z515,(R Z7448 u16 16),Z515,Z515⟩,(R (R Z1547 u78 78) u96 96),(R u57 Z2928 57),(R (R Z5161 u107 107) u120 120)⟩,⟨⟨(R Z757 u111 111),(R (R Z7765 u46 46) u64 64),(R Z757 u111 111),(R Z757 u111 111)⟩,(R u68 Z1848 68),Z3424,(R Z5531 u127 127)⟩,⟨(R u117 Z1067 117),(R Z2078 u112 112),Z3760,(R (R Z5821 u109 109) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5834 u109 109) u120 120) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1088,(R u57 Z2089 57),Z3780⟩,⟨⟨Z248,(R Z7136 u64 64),Z248,Z248⟩,Z1311,Z2598,(R (R Z4646 u109 109) u127 127)⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z7460 u16 16) u64 64),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,(R u32 Z1554 32),(R u57 Z2954 57),(R (R Z5171 u109 109) u127 127)⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z7803,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,(R u68 Z1859 68),Z3446,(R (R Z5551 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6783 u16 16),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1119,(R u47 Z2194 47),Z3837⟩,⟨⟨Z323,(R Z7247 u64 64),Z323,Z323⟩,Z1394,(R u53 Z2725 53),(R (R Z4825 u78 78) u127 127)⟩,⟨⟨(R u68 Z592 68),(R Z7538 u64 64),(R u68 Z592 68),(R u68 Z592 68)⟩,(R (R (R Z1604 u91 91) u96 96) u127 127),(R u57 (R u53 Z3123 53) 57),(R Z5267 u127 127)⟩,⟨Z911,(R Z1946 u46 46),Z3577,(R (R Z5679 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z6880 u46 46) u64 64),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1163,(R (R (R Z2396 u78 78) u109 109) u112 112),Z3883⟩,⟨⟨(R u68 Z371 68),(R Z7342 u64 64),(R u68 Z371 68),(R u68 Z371 68)⟩,(R (R Z1496 u89 89) u125 125),(R u53 Z2757 53),(R Z4975 u120 120)⟩,⟨⟨Z660,Z7650,Z660,Z660⟩,Z1734,Z3317,(R (R Z5382 u107 107) u109 109)⟩,⟨(R u4 Z982 4),Z1974,Z3620,(R (R Z5749 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z7000 u64 64),(R u68 Z174 68),(R u68 Z174 68)⟩,(R u32 Z1197 32),(R u47 Z2414 47),(R Z4196 u91 91)⟩,⟨⟨Z461,(R Z7429 u16 16),Z461,Z461⟩,(R u32 Z1514 32),(R u53 Z2818 53),Z5071⟩,⟨⟨Z734,(R Z7704 u64 64),Z734,Z734⟩,Z1818,Z3382,(R (R (R Z5480 u91 91) u107 107) u127 127)⟩,⟨(R u53 Z1027 53),(R Z2028 u111 111),Z3725,(R (R (R Z5798 u107 107) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5846 u112 112) u115 115) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1098,Z2151,Z3801⟩,⟨⟨Z270,(R Z7173 u16 16),Z270,Z270⟩,Z1331,(R (R Z2610 u113 113) u122 122),(R (R Z4672 u112 112) u127 127)⟩,⟨⟨(R u4 Z560 4),(R Z7474 u16 16),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u32 Z1558 32),(R u124 (R u123 Z3084 123) 124),(R (R Z5177 u112 112) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z7817 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u68 Z1864 68),Z3489,(R (R Z5562 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z6789 u16 16) u46 46),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1126,Z2242,Z3866⟩,⟨⟨Z330,(R (R Z7289 u46 46) u64 64),Z330,Z330⟩,(R Z1418 u60 60),(R u53 Z2732 53),(R (R (R Z4875 u78 78) u107 107) u127 127)⟩,⟨⟨Z605,(R Z7596 u64 64),Z605,Z605⟩,(R u32 Z1617 32),(R (R Z3182 u46 46) u64 64),(R Z5283 u107 107)⟩,⟨Z917,Z1954,Z3589,(R (R Z5686 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z6908,(R u4 Z157 4),(R u4 Z157 4)⟩,Z1176,(R u47 Z2402 47),(R (R Z4020 u78 78) u109 109)⟩,⟨⟨(R u68 Z378 68),(R Z7401 u16 16),(R u68 Z378 68),(R u68 Z378 68)⟩,Z1500,(R u53 Z2763 53),(R Z5011 u127 127)⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z7658,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,Z1746,Z3337,(R (R Z5396 u109 109) u127 127)⟩,⟨(R u4 Z989 4),(R u47 Z1982 47),Z3637,(R (R Z5761 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R Z7033 u46 46) u64 64),(R u1 Z192 1),(R u1 Z192 1)⟩,(R (R Z1230 u96 96) u120 120),(R u47 Z2418 47),(R Z4405 u120 120)⟩,⟨⟨(R Z487 u78 78),(R Z7438 u16 16),(R Z487 u78 78),(R Z487 u78 78)⟩,Z1518,(R u117 Z2848 117),(R Z5108 u112 112)⟩,⟨⟨Z743,Z7739,Z743,Z743⟩,(R u4 Z1828 4),Z3390,(R (R (R Z5487 u91 91) u109 109) u127 127)⟩,⟨(R u117 Z1053 117),Z2033,Z3732,(R (R Z5809 u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6129,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1103,Z2175,Z3823⟩,⟨⟨(R Z280 u78 78),(R Z7193 u16 16),(R Z280 u78 78),(R Z280 u78 78)⟩,(R (R Z1338 u89 89) u122 122),(R Z2635 u59 59),(R Z4766 u78 78)⟩,⟨⟨(R u68 Z577 68),(R (R Z7482 u16 16) u64 64),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u32 Z1562 32),(R u124 (R u123 Z3088 123) 124),(R Z5192 u127 127)⟩,⟨⟨Z882,(R (R Z7851 u46 46) u64 64),Z882,Z882⟩,(R u117 Z1903 117),Z3527,(R Z5570 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z6820,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1134,(R Z2266 u60 60),Z3875⟩,⟨⟨(R u4 Z341 4),(R Z7297 u16 16),(R u4 Z341 4),(R u4 Z341 4)⟩,Z1447,(R u117 Z2741 117),(R (R (R Z4888 u78 78) u112 112) u127 127)⟩,⟨⟨Z637,Z7633,Z637,Z637⟩,(R (R u32 (R Z1631 u16 16) 32) u64 64),Z3200,(R Z5290 u109 109)⟩,⟨(R Z966 u115 115),Z1963,Z3595,(R (R Z5717 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z6937 u16 16),(R u68 Z162 68),(R u68 Z162 68)⟩,Z1181,(R u47 Z2406 47),Z4060⟩,⟨⟨(R u1 Z392 1),(R Z7417 u16 16),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u32 Z1504 32),(R u117 Z2787 117),(R (R Z5028 u107 107) u127 127)⟩,⟨⟨(R u47 Z720 47),(R Z7672 u64 64),(R u47 Z720 47),(R u47 Z720 47)⟩,Z1762,Z3352,(R (R Z5423 u91 91) u109 109)⟩,⟨(R u68 Z1004 68),Z2004,Z3647,(R (R (R Z5789 u107 107) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z7073 u16 16),(R u65 Z208 65),(R u65 Z208 65)⟩,(R (R Z1234 u96 96) u120 120),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z4590 u107 107) u109 109)⟩,⟨⟨Z493,(R (R Z7443 u16 16) u64 64),Z493,Z493⟩,Z1533,(R Z2883 u64 64),(R (R Z5157 u107 107) u109 109)⟩,⟨⟨(R Z754 u111 111),(R Z7755 u46 46),(R Z754 u111 111),(R Z754 u111 111)⟩,(R u4 Z1836 4),Z3417,(R Z5524 u109 109)⟩,⟨(R u117 Z1062 117),Z2057,Z3739,(R (R Z5817 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6733 u16 16),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1114,(R (R Z2185 u105 105) u122 122),Z3830⟩,⟨⟨Z303,(R (R Z7201 u16 16) u64 64),Z303,Z303⟩,Z1349,(R (R Z2715 u115 115) u120 120),(R Z4789 u78 78)⟩,⟨⟨(R u68 Z586 68),Z7503,(R u68 Z586 68),(R u68 Z586 68)⟩,Z1568,(R u124 (R Z3104 u122 122) 124),(R Z5226 u107 107)⟩,⟨Z897,Z1924,Z3563,(R Z5586 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z6842,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1151,(R u124 Z2284 124),Z3879⟩,⟨⟨(R u68 Z361 68),(R (R Z7303 u16 16) u46 46),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1472,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4951 u127 127)⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z7645,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,(R u65 Z1689 65),(R (R Z3207 u122 122) u125 125),(R Z5308 u120 120)⟩,⟨(R u4 Z973 4),Z1968,Z3615,(R (R Z5725 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z6945 u16 16) u64 64),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1186,(R u47 Z2410 47),Z4116⟩,⟨⟨(R u65 Z424 65),(R (R Z7422 u16 16) u64 64),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1510,(R u53 Z2807 53),(R (R Z5041 u112 112) u127 127)⟩,⟨⟨(R u47 Z724 47),(R Z7681 u64 64),(R u47 Z724 47),(R u47 Z724 47)⟩,Z1790,Z3359,(R (R Z5450 u91 91) u120 120)⟩,⟨(R u68 Z1012 68),Z2013,Z3691,(R (R Z5794 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z7081 u16 16) u64 64),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1288,Z2575,(R (R Z4622 u109 109) u112 112)⟩,⟨⟨Z517,(R (R Z7449 u16 16) u46 46),Z517,Z517⟩,(R (R Z1549 u78 78) u96 96),(R (R u57 Z2929 57) u59 59),(R Z5163 u107 107)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z7768 u64 64),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R u68 Z1851 68),Z3425,(R Z5535 u112 112)⟩,⟨(R u117 Z1069 117),(R (R Z2080 u112 112) u120 120),Z3761,(R (R (R Z5822 u109 109) u112 112) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5837 u109 109) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1090,(R u57 Z2095 57),Z3786⟩,⟨⟨Z249,(R Z7162 u64 64),Z249,Z249⟩,Z1313,Z2602,(R (R Z4647 u109 109) u127 127)⟩,⟨⟨(R u4 Z548 4),(R Z7463 u16 16),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u32 Z1555 32),(R u57 Z2955 57),(R Z5172 u112 112)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z7806,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,(R u68 Z1860 68),Z3452,(R (R Z5552 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6784 u16 16),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1123,(R u47 Z2196 47),Z3841⟩,⟨⟨Z327,(R Z7256 u64 64),Z327,Z327⟩,(R u32 Z1395 32),(R u53 Z2726 53),(R (R Z4864 u78 78) u120 120)⟩,⟨⟨Z599,Z7568,Z599,Z599⟩,(R u32 Z1607 32),(R (R Z3179 u46 46) u64 64),(R (R Z5277 u107 107) u109 109)⟩,⟨Z913,(R Z1948 u46 46),Z3581,(R (R Z5680 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z6883 u64 64),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1164,(R (R (R Z2397 u78 78) u109 109) u112 112),Z3884⟩,⟨⟨(R u68 Z372 68),(R Z7361 u64 64),(R u68 Z372 68),(R u68 Z372 68)⟩,(R Z1497 u125 125),(R u53 Z2758 53),(R Z4978 u127 127)⟩,⟨⟨Z669,(R Z7651 u64 64),Z669,Z669⟩,Z1736,Z3319,(R (R Z5383 u107 107) u112 112)⟩,⟨(R u4 Z984 4),Z1975,Z3632,(R (R Z5753 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z7008 u64 64),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1209,(R u47 Z2415 47),(R Z4220 u107 107)⟩,⟨⟨Z462,(R (R Z7430 u16 16) u46 46),Z462,Z462⟩,(R u32 Z1515 32),(R u53 Z2819 53),(R Z5072 u127 127)⟩,⟨⟨Z736,(R Z7722 u64 64),Z736,Z736⟩,(R u4 Z1822 4),Z3384,(R (R (R Z5481 u91 91) u109 109) u112 112)⟩,⟨(R u53 Z1032 53),(R Z2029 u111 111),Z3726,(R (R Z5800 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1100,(R Z2159 u46 46),Z3803⟩,⟨⟨(R Z275 u78 78),Z7179,(R Z275 u78 78),(R Z275 u78 78)⟩,(R Z1335 u89 89),(R (R Z2611 u113 113) u122 122),(R Z4754 u78 78)⟩,⟨⟨(R u4 Z561 4),(R (R Z7475 u16 16) u46 46),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u32 Z1559 32),(R u124 (R u123 Z3085 123) 124),(R Z5182 u127 127)⟩,⟨⟨(R u65 Z843 65),Z7835,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1871,Z3493,(R (R Z5565 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z6792 u16 16) u64 64),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1127,Z2243,Z3868⟩,⟨⟨Z334,(R Z7293 u16 16),Z334,Z334⟩,(R u124 Z1435 124),(R u53 Z2736 53),(R (R (R Z4876 u78 78) u109 109) u112 112)⟩,⟨⟨Z606,(R Z7604 u64 64),Z606,Z606⟩,(R (R u32 Z1628 32) u64 64),(R Z3183 u46 46),(R (R Z5284 u107 107) u127 127)⟩,⟨Z935,Z1959,Z3591,(R (R Z5692 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z6916 u64 64),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1178,(R u47 Z2403 47),(R (R Z4048 u78 78) u127 127)⟩,⟨⟨(R u68 Z379 68),(R (R Z7407 u16 16) u46 46),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u32 Z1501 32),(R u117 Z2784 117),(R Z5013 u109 109)⟩,⟨⟨Z705,(R Z7659 u64 64),Z705,Z705⟩,Z1755,Z3339,(R Z5401 u112 112)⟩,⟨(R u4 Z990 4),Z1984,Z3641,(R (R Z5764 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z7053 u16 16),(R u65 Z202 65),(R u65 Z202 65)⟩,(R Z1231 u120 120),(R u47 Z2420 47),(R Z4407 u120 120)⟩,⟨⟨(R Z488 u78 78),(R Z7439 u16 16),(R Z488 u78 78),(R Z488 u78 78)⟩,Z1519,Z2878,(R Z5111 u120 120)⟩,⟨⟨Z745,(R Z7740 u64 64),Z745,Z745⟩,(R u4 Z1831 4),Z3412,(R (R (R Z5493 u91 91) u112 112) u127 127)⟩,⟨(R u117 Z1056 117),Z2038,Z3733,(R (R (R Z5810 u107 107) u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6453,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1105,Z2177,Z3826⟩,⟨⟨Z281,(R Z7196 u16 16),Z281,Z281⟩,(R (R Z1339 u89 89) u122 122),Z2666,(R (R Z4776 u78 78) u109 109)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z7485 u16 16) u46 46) u64 64),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u32 Z1563 32),(R u124 Z3095 124),(R Z5208 u91 91)⟩,⟨Z885,(R u117 Z1907 117),Z3531,(R (R Z5571 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z6825 u46 46),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1135,(R Z2267 u60 60),Z3876⟩,⟨⟨(R u4 Z346 4),(R Z7298 u16 16),(R u4 Z346 4),(R u4 Z346 4)⟩,Z1469,(R u117 Z2744 117),(R (R Z4903 u78 78) u127 127)⟩,⟨⟨Z639,(R Z7642 u64 64),Z639,Z639⟩,(R (R u32 (R Z1632 u16 16) 32) u64 64),Z3204,(R (R Z5291 u109 109) u127 127)⟩,⟨(R (R Z967 u91 91) u115 115),Z1964,Z3596,(R (R Z5718 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z6940 u16 16),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1182,(R u47 Z2407 47),Z4068⟩,⟨⟨(R u1 Z398 1),(R Z7418 u16 16),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1505,(R u117 Z2788 117),(R (R Z5029 u109 109) u112 112)⟩,⟨⟨(R u47 Z721 47),(R Z7674 u46 46),(R u47 Z721 47),(R u47 Z721 47)⟩,Z1782,Z3353,(R (R Z5424 u91 91) u112 112)⟩,⟨(R u68 Z1006 68),Z2007,Z3651,(R (R Z5790 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z7076 u16 16),(R u65 Z212 65),(R u65 Z212 65)⟩,(R u57 Z1239 57),(R u57 (R u53 Z2512 53) 57),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨Z503,(R Z7444 u16 16),Z503,Z503⟩,Z1535,(R u57 Z2918 57),(R (R Z5158 u107 107) u112 112)⟩,⟨⟨(R Z755 u111 111),(R Z7758 u64 64),(R Z755 u111 111),(R Z755 u111 111)⟩,(R u4 Z1837 4),Z3420,(R Z5525 u112 112)⟩,⟨(R u117 Z1064 117),Z2060,Z3741,(R (R (R Z5818 u109 109) u112 112) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6764 u16 16),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1115,(R (R Z2186 u105 105) u122 122),Z3832⟩,⟨⟨Z304,(R Z7226 u64 64),Z304,Z304⟩,Z1358,(R u53 Z2721 53),(R (R Z4792 u78 78) u112 112)⟩,⟨⟨(R u68 Z587 68),(R Z7511 u64 64),(R u68 Z587 68),(R u68 Z587 68)⟩,Z1593,(R u57 (R u53 Z3110 53) 57),(R Z5228 u112 112)⟩,⟨Z899,Z1928,Z3566,(R Z5662 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z6844 u46 46),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1157,(R (R Z2290 u107 107) u112 112),Z3880⟩,⟨⟨(R u68 Z365 68),(R Z7305 u16 16),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1476,(R u53 Z2754 53),(R Z4952 u91 91)⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z7646,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,(R u65 Z1692 65),(R (R Z3209 u122 122) u125 125),(R (R Z5309 u120 120) u127 127)⟩,⟨(R u4 Z976 4),Z1970,Z3616,(R (R Z5728 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z6970 u64 64),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u32 Z1191 32),(R u47 Z2411 47),(R Z4118 u127 127)⟩,⟨⟨Z440,(R Z7424 u16 16),Z440,Z440⟩,(R u32 Z1511 32),(R u53 Z2808 53),(R Z5064 u107 107)⟩,⟨⟨(R u47 Z725 47),(R (R Z7684 u46 46) u64 64),(R u47 Z725 47),(R u47 Z725 47)⟩,(R Z1813 u107 107),Z3373,(R (R (R Z5473 u91 91) u107 107) u109 109)⟩,⟨(R u68 Z1013 68),(R Z2024 u111 111),Z3707,(R (R (R Z5795 u107 107) u109 109) u127 127)⟩⟩,⟨⟨⟨Z225,Z7108,Z225,Z225⟩,Z1302,Z2576,(R (R Z4633 u109 109) u120 120)⟩,⟨⟨Z518,(R (R Z7452 u16 16) u64 64),Z518,Z518⟩,(R (R Z1550 u78 78) u96 96),(R u57 Z2951 57),(R (R Z5164 u107 107) u127 127)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z7781 u64 64),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,(R u68 Z1853 68),Z3427,(R Z5538 u120 120)⟩,⟨Z1076,(R (R Z2081 u112 112) u120 120),Z3763,(R (R Z5827 u109 109) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16682 ok16682)
