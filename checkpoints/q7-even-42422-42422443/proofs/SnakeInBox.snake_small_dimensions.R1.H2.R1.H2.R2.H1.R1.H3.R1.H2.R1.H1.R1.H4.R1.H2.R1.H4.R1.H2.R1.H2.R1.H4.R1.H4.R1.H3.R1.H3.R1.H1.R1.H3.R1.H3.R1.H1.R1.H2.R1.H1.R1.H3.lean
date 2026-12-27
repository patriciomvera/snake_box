import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s9931 : Store4 := (node (node (node (node (node (lf 1597573) (lf 7315693613) (lf 138546787516480) (lf 1597573)) (node (lf 14966595735) (lf 3522861) (lf 8191345264005464424508) (lf 14966595735)) (node (lf 94905178115550791936065562) (lf 8926396468) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8191291231262545068174) (lf 11543150636) (lf 8191291231262545068174) (lf 8191291231262545068174))) (node (node (lf 1384583) (lf 8523735087) (lf 138546787516502) (lf 1384583)) (node (lf 3959791659) (lf 3391845) (lf 3959791659) (lf 3959791659)) (node (lf 68723839311917) (lf 112159112495180) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725987057741) (lf 837765195719196718) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 81000834017446539126980612) (lf 1040507) (lf 138546787516512) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 3449251) (lf 103915460010125) (lf 103915460010125)) (node (lf 1564859) (lf 1089662) (lf 1564859) (lf 1564859)) (node (lf 827491) (lf 102258876825652) (lf 827491) (lf 827491))) (node (node (lf 10182728842672787832836) (lf 3416479) (lf 8117414153830718210074) (lf 10182728842672787832836)) (node (lf 62126769446929) (lf 3539327) (lf 62126769446929) (lf 62126769446929)) (node (lf 7047028805) (lf 6442876956) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 12482953274) (lf 909355) (lf 909355)))) (node (node (node (lf 1155205) (lf 16980484325) (lf 13691191372) (lf 1155205)) (node (lf 11208532131) (lf 3440955) (lf 120960238452816) (lf 11208532131)) (node (lf 104466155389082) (lf 1026922978548154426) (lf 104466155389082) (lf 104466155389082)) (node (lf 1712209) (lf 94564442964012) (lf 1712209) (lf 1712209))) (node (node (lf 1646725) (lf 13577312605488510795824) (lf 983136) (lf 1646725)) (node (lf 11745452195) (lf 3457387) (lf 11745452195) (lf 11745452195)) (node (lf 68723570810909) (lf 113258623926350) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980353229) (lf 95665028333614) (lf 16980353229) (lf 16980353229))) (node (node (lf 13892968591) (lf 14020088513050675216444) (lf 96766418878476) (lf 13892968591)) (node (lf 8707709974640019669132) (lf 3391869) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 35738356260913) (lf 8926396512) (lf 35738356260913) (lf 35738356260913)) (node (lf 107598678076771388835266596) (lf 13825065012) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3825410069) (lf 3227913) (lf 13959954512) (lf 3825410069)) (node (lf 97318323159184) (lf 94566926254124) (lf 97318323159184) (lf 97318323159184)) (node (lf 13893198019) (lf 138546787123228) (lf 13893198019) (lf 13893198019)) (node (lf 1941675) (lf 12483280954) (lf 1941675) (lf 1941675)))) (node (node (node (lf 122887) (lf 16980484269) (lf 13825212494) (lf 122887)) (node (lf 1026913085091496068) (lf 3547567) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 33539064504365) (lf 1089600) (lf 33539064504365) (lf 33539064504365)) (node (lf 114912656949392) (lf 11543642156) (lf 114912656949392) (lf 114912656949392))) (node (node (lf 1646745) (lf 8121131061) (lf 917606) (lf 1646745)) (node (lf 1417261) (lf 3441009) (lf 1417261) (lf 1417261)) (node (lf 16912982202) (lf 1106006) (lf 16912982202) (lf 16912982202)) (node (lf 69825498701911) (lf 1135002771931185198) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 10805715085) (lf 16980476124) (lf 103363622961166) (lf 10805715085)) (node (lf 8781505959783715651726) (lf 3506557) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1441187619047702584) (lf 125353252028516) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13208364209916567371846) (lf 16912449588) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 12550627475) (lf 3277077) (lf 122056797306916) (lf 12550627475)) (node (lf 93091568025198314593337380) (lf 1135001673023848492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 42336231399437) (lf 835612) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857723052202) (lf 704576) (lf 130857723052202) (lf 130857723052202)))) (node (node (node (lf 1368199) (lf 7584211023) (lf 835670) (lf 1368199)) (node (lf 3825606697) (lf 3408225) (lf 3825606697) (lf 3825606697)) (node (lf 35738221977645) (lf 112159112216652) (lf 35738221977645) (lf 35738221977645)) (node (lf 1777753) (lf 1135001672419770412) (lf 1777753) (lf 1777753))) (node (node (lf 1812062219) (lf 1693419988130267224) (lf 16912449656) (lf 1812062219)) (node (lf 90673421238059478307651596) (lf 3252619) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 69823350956091) (lf 15301910628) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690018385) (lf 11677974574) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1543675923) (lf 1720444884832075870) (lf 127553281785876) (lf 1543675923)) (node (lf 62125695688749) (lf 3408255) (lf 62125695688749) (lf 62125695688749)) (node (lf 15369609413) (lf 94562295316508) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642343) (lf 12482773050) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10478164998020038606860) (lf 3391773) (lf 104465416306736) (lf 10478164998020038606860)) (node (lf 66524816023605) (lf 102263507337268) (lf 66524816023605) (lf 66524816023605)) (node (lf 8707854109071898132620) (lf 138546787385372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194637) (lf 16912449600) (lf 7584194637) (lf 7584194637))))) (node (node (node (node (lf 7158066364012550996100) (lf 8389501005) (lf 13690912844) (lf 7158066364012550996100)) (node (lf 14966595727) (lf 3424565) (lf 120958896275516) (lf 14966595727)) (node (lf 105016045559963) (lf 8926462004) (lf 105016045559963) (lf 105016045559963)) (node (lf 8781650092566125297806) (lf 94565516607532) (lf 8781650092566125297806) (lf 8781650092566125297806))) (node (node (lf 1187973) (lf 16040714415) (lf 15301640288) (lf 1187973)) (node (lf 3959808043) (lf 3457381) (lf 3959808043) (lf 3959808043)) (node (lf 68723839311901) (lf 1135019265209892940) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555702301) (lf 9297996778346138517550) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 918828891447050372) (lf 1007675) (lf 8456634464) (lf 918828891447050372)) (node (lf 6936768500368374268044) (lf 3506553) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12819325103) (lf 1032199) (lf 12819325103) (lf 12819325103)) (node (lf 843875) (lf 524340) (lf 843875) (lf 843875))) (node (node (lf 83572884127876) (lf 3514795) (lf 103364428267546) (lf 83572884127876)) (node (lf 97318457409704) (lf 8926396444) (lf 97318457409704) (lf 97318457409704)) (node (lf 14027399367) (lf 8456142876) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 12483035194) (lf 614443) (lf 614443)))) (node (node (node (lf 1220741) (lf 15906676941) (lf 138552156323916) (lf 1220741)) (node (lf 11476967587) (lf 3375425) (lf 122060555403356) (lf 11476967587)) (node (lf 1548349) (lf 102263507779642) (lf 1548349) (lf 1548349)) (node (lf 62127843434573) (lf 1135001672419377196) (lf 62127843434573) (lf 62127843434573))) (node (node (lf 1253521) (lf 811059) (lf 16912449632) (lf 1253521)) (node (lf 12550791339) (lf 3285391) (lf 12550791339) (lf 12550791339)) (node (lf 68723570745373) (lf 704517) (lf 68723570745373) (lf 68723570745373)) (node (lf 16913244364) (lf 1135002771931004974) (lf 16913244364) (lf 16913244364))) (node (node (lf 1140973581) (lf 14020088513050138345532) (lf 114358605185036) (lf 1140973581)) (node (lf 8707709976289488437388) (lf 3416479) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 35738356228145) (lf 138547391594592) (lf 35738356228145) (lf 35738356228145)) (node (lf 129757943210180) (lf 704564) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 10805780629) (lf 3260681) (lf 14765260892) (lf 10805780629)) (node (lf 3959857203) (lf 1026915281966759980) (lf 3959857203) (lf 3959857203)) (node (lf 13893197963) (lf 13690830876) (lf 13893197963) (lf 13893197963)) (node (lf 1958091) (lf 102263038017594) (lf 1958091) (lf 1958091)))) (node (node (node (lf 188423) (lf 15906480301) (lf 138552290541646) (lf 188423)) (node (lf 96218610196643) (lf 3457357) (lf 96218610196643) (lf 96218610196643)) (node (lf 33539064504349) (lf 125353251864640) (lf 33539064504349) (lf 33539064504349)) (node (lf 14497120404) (lf 11543756844) (lf 14497120404) (lf 14497120404))) (node (node (lf 1646761) (lf 8389566565) (lf 983152) (lf 1646761)) (node (lf 24741897609229) (lf 3457393) (lf 24741897609229) (lf 24741897609229)) (node (lf 16912982188) (lf 8926396502) (lf 16912982188) (lf 16912982188)) (node (lf 69825498701903) (lf 11677728814) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 11879587985) (lf 16980476092) (lf 122055320911886) (lf 11879587985)) (node (lf 8781505959233624260750) (lf 3539325) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1441187619047702576) (lf 138547391594608) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1908841) (lf 1032244) (lf 1908841) (lf 1908841))) (node (node (lf 12550627467) (lf 3211543) (lf 127554355527716) (lf 12550627467)) (node (lf 93091568025196665124454420) (lf 11678031918) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 100344827939109294114947140) (lf 983068) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 786496) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1630343) (lf 7584210991) (lf 917590) (lf 1630343)) (node (lf 11342766245) (lf 3473761) (lf 11342766245) (lf 11342766245)) (node (lf 35738221977629) (lf 112159112298572) (lf 35738221977629) (lf 35738221977629)) (node (lf 66526963769431) (lf 1135001672554086444) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 10403029131) (lf 1693419988130267192) (lf 1032312) (lf 10403029131)) (node (lf 90673421238057828838834188) (lf 3375481) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 69823350956079) (lf 1089648) (lf 69823350956079) (lf 69823350956079)) (node (lf 1585320401457348696) (lf 95665028595758) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1812111379) (lf 1720444884832075838) (lf 8117414151631694954518) (lf 1812111379)) (node (lf 62126769446959) (lf 3441023) (lf 62126769446959) (lf 62126769446959)) (node (lf 56630687948871) (lf 94564442800156) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642341) (lf 102262098100282) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805797015) (lf 3490077) (lf 114361021104176) (lf 10805797015)) (node (lf 12416516248) (lf 8926003252) (lf 12416516248) (lf 12416516248)) (node (lf 1695823) (lf 783720899605282860) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 1032256) (lf 7584194605) (lf 7584194605))))) (node (node (node (node (lf 106501) (lf 8389500973) (lf 13690994764) (lf 106501)) (node (lf 14966841505) (lf 3359035) (lf 122058407919676) (lf 14966841505)) (node (lf 104466222637226) (lf 138547391594548) (lf 104466222637226) (lf 104466222637226)) (node (lf 8781650092566125265038) (lf 94566456131628) (lf 8781650092566125265038) (lf 8781650092566125265038))) (node (node (lf 1253509) (lf 13577312605488510992464) (lf 835680) (lf 1253509)) (node (lf 11745468587) (lf 3457383) (lf 11745468587) (lf 11745468587)) (node (lf 33538661785629) (lf 13825515598) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725987057693) (lf 11677466670) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 9961448974183116652550) (lf 14020088513050675347548) (lf 13959454800) (lf 9961448974183116652550)) (node (lf 8707709976289488486564) (lf 3219847) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1564847) (lf 1106046) (lf 1564847) (lf 1564847)) (node (lf 57731139018789) (lf 138546787123252) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1252013892092182534) (lf 3547567) (lf 990895282852692028) (lf 1252013892092182534)) (node (lf 97318457409680) (lf 94566925991980) (lf 97318457409680) (lf 97318457409680)) (node (lf 1663051) (lf 524316) (lf 1663051) (lf 1663051)) (node (lf 109412288176133264657432618) (lf 12483166266) (lf 109412288176133264657432618) (lf 109412288176133264657432618)))) (node (node (node (lf 1351813) (lf 15906676909) (lf 13691240524) (lf 1351813)) (node (lf 55528894341157) (lf 3473729) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738222026805) (lf 102263507845178) (lf 35738222026805) (lf 35738222026805)) (node (lf 62128917192783) (lf 11543429164) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 1384593) (lf 8389599349) (lf 1032288) (lf 1384593)) (node (lf 12550758563) (lf 3375473) (lf 12550758563) (lf 12550758563)) (node (lf 139100906021037) (lf 1089622) (lf 139100906021037) (lf 139100906021037)) (node (lf 1826911) (lf 11677646894) (lf 1826911) (lf 1826911))) (node (node (lf 5435957263) (lf 114852565098911132447113276) (lf 122055186694156) (lf 5435957263)) (node (lf 34637904994347) (lf 3441021) (lf 34637904994347) (lf 34637904994347)) (node (lf 35738222010417) (lf 125353251881060) (lf 35738222010417) (lf 35738222010417)) (node (lf 127558718357668) (lf 786484) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 12416458905) (lf 3195149) (lf 14899478622) (lf 12416458905)) (node (lf 31339638464533) (lf 94566926385196) (lf 31339638464533) (lf 31339638464533)) (node (lf 1679437) (lf 704540) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 13690830912) (lf 1958059) (lf 1958059)))) (node (node (node (lf 1171591) (lf 7584211047) (lf 13825458254) (lf 1171591)) (node (lf 11745435815) (lf 3457359) (lf 11745435815) (lf 11745435815)) (node (lf 68723570860085) (lf 8926396480) (lf 68723570860085) (lf 68723570860085)) (node (lf 14765555860) (lf 94565516967980) (lf 14765555860) (lf 14765555860))) (node (node (lf 7379454317793767374980) (lf 8389566517) (lf 16912449648) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 3482023) (lf 26941055082509) (lf 26941055082509)) (node (lf 1564735) (lf 1089632) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 11677859886) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 14027071633) (lf 16980345020) (lf 10738630676) (lf 14027071633)) (node (lf 1450033) (lf 3359103) (lf 1450033) (lf 1450033)) (node (lf 1613893) (lf 138547391594616) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 138546787385396) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 15944730714125) (lf 3227927) (lf 101166881374256) (lf 15944730714125)) (node (lf 104465954029718) (lf 1026916381478387758) (lf 104465954029718) (lf 104465954029718)) (node (lf 100344827939109294114947084) (lf 16912449564) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194661) (lf 15301640256) (lf 7584194661) (lf 7584194661)))) (node (node (node (lf 79791760605869320014184452) (lf 8523735143) (lf 16912449622) (lf 79791760605869320014184452)) (node (lf 15637749925) (lf 3490145) (lf 15637749925) (lf 15637749925)) (node (lf 68723839311925) (lf 112159112347724) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332287348761) (lf 95661807009838) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 1155085) (lf 1693419988130136120) (lf 16912466044) (lf 1155085)) (node (lf 103915728511117) (lf 3408249) (lf 103915728511117) (lf 103915728511117)) (node (lf 69823216705583) (lf 1089656) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401457348688) (lf 95665028644910) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1812127763) (lf 1720444884831944766) (lf 103364159832086) (lf 1812127763)) (node (lf 62126769446957) (lf 3473791) (lf 62126769446957) (lf 62126769446957)) (node (lf 109964519030918) (lf 4295393308) (lf 109964519030918) (lf 109964519030918)) (node (lf 128108407095464) (lf 1135009369000771642) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10805797007) (lf 3375405) (lf 122058139484216) (lf 10805797007)) (node (lf 94905178124558541550665770) (lf 112159112134708) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 100949364644900102929465414) (lf 9297942734051098345516) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501029) (lf 7516979264) (lf 8389501029) (lf 8389501029))))) (node (node (node (node (lf 172037) (lf 7315497005) (lf 13691125836) (lf 172037)) (node (lf 10805772432) (lf 3391803) (lf 114362363281476) (lf 10805772432)) (node (lf 104466222637210) (lf 102263507386426) (lf 104466222637210) (lf 104466222637210)) (node (lf 8781650092016033906830) (lf 11543248940) (lf 8781650092016033906830) (lf 8781650092016033906830))) (node (node (lf 1384581) (lf 13577312605488510992432) (lf 917600) (lf 1384581)) (node (lf 12550774955) (lf 3359083) (lf 12550774955) (lf 12550774955)) (node (lf 68723570810925) (lf 13825531982) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718491165) (lf 95663954591790) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 9961593089371192508422) (lf 14020088513050675347516) (lf 10738565132) (lf 9961593089371192508422)) (node (lf 8707655931444491223180) (lf 3375485) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 35738356260921) (lf 125353251864672) (lf 35738356260921) (lf 35738356260921)) (node (lf 107598678076773038304280612) (lf 13690830900) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1677910037) (lf 3383707) (lf 12617777212) (lf 1677910037)) (node (lf 97318457376912) (lf 918828890909671468) (lf 97318457376912) (lf 97318457376912)) (node (lf 13893214411) (lf 6442975260) (lf 13893214411) (lf 13893214411)) (node (lf 1941707) (lf 138550948364346) (lf 1941707) (lf 1941707)))) (node (node (node (lf 1613957) (lf 16980484301) (lf 13825130574) (lf 1613957)) (node (lf 774711505958748292) (lf 3522881) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738222026797) (lf 1135009369605242938) (lf 35738222026797) (lf 35738222026797)) (node (lf 62128917192781) (lf 11543511084) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 1384601) (lf 8121131109) (lf 15301853284) (lf 1384601)) (node (lf 12550758539) (lf 3408241) (lf 12550758539) (lf 12550758539)) (node (lf 12685099180) (lf 704519) (lf 12685099180) (lf 12685099180)) (node (lf 53332690001999) (lf 95664357425198) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 3288473613) (lf 139104127525053) (lf 8117414147233648443406) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 3473789) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 11806208975238779568176) (lf 125353251962980) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 129757741613220) (lf 917556) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 1269787) (lf 3244303) (lf 114360215797796) (lf 1269787)) (node (lf 33538661720085) (lf 94566926450732) (lf 33538661720085) (lf 33538661720085)) (node (lf 44535388921869) (lf 786460) (lf 44535388921869) (lf 44535388921869)) (node (lf 1663147) (lf 13825065024) (lf 1663147) (lf 1663147)))) (node (node (node (lf 1237127) (lf 8523751535) (lf 786518) (lf 1237127)) (node (lf 11745419427) (lf 3375457) (lf 11745419427) (lf 11745419427)) (node (lf 68723570860061) (lf 138547391594560) (lf 68723570860061) (lf 68723570860061)) (node (lf 52232775721031) (lf 1135001672419639340) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 1006739467) (lf 7852564533) (lf 1032304) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 3539313) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 35738356244527) (lf 1106016) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827022) (lf 138550143057966) (lf 1827022) (lf 1827022))) (node (node (lf 14027202705) (lf 139104060407996) (lf 122055723565076) (lf 14027202705)) (node (lf 35737416622125) (lf 3383707) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758931139) (lf 94561490010140) (lf 13758931139) (lf 13758931139)) (node (lf 66527500755045) (lf 138546921832500) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 51129237020685) (lf 3375389) (lf 103365904662576) (lf 51129237020685)) (node (lf 35737953542169) (lf 95666438012974) (lf 35737953542169) (lf 35737953542169)) (node (lf 8707800064226900869260) (lf 1032220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389533805) (lf 917568) (lf 8389533805) (lf 8389533805)))) (node (node (node (lf 1253511) (lf 7449927759) (lf 1032278) (lf 1253511)) (node (lf 3154485291) (lf 3514795) (lf 3154485291) (lf 3154485291)) (node (lf 35738221912093) (lf 112159112429644) (lf 35738221912093) (lf 35738221912093)) (node (lf 1810525) (lf 11677368366) (lf 1810525) (lf 1810525))) (node (node (lf 42334217805837) (lf 1024123) (lf 125351171489888) (lf 42334217805837)) (node (lf 130304812916909) (lf 3424633) (lf 130304812916909) (lf 130304812916909)) (node (lf 12819325103) (lf 16912523388) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401323098192) (lf 1135002771931398190) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 10403094675) (lf 14093884496544365527102) (lf 122055857782806) (lf 10403094675)) (node (lf 62126769446953) (lf 3506559) (lf 62126769446953) (lf 62126769446953)) (node (lf 7047028807) (lf 426012) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 112162668904506) (lf 892971) (lf 892971))) (node (node (lf 14966595739) (lf 3457325) (lf 104466221613116) (lf 14966595739)) (node (lf 94905178124558541550665754) (lf 125353251864628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 100949364644900102929465358) (lf 94562295382060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315693645) (lf 138546787385408) (lf 7315693645) (lf 7315693645))))))
set_option maxRecDepth 524288 in
private def p9931 : Prog := (q (q (ReplayFast.packedGroup 6 0x8b40fb8217095a0a0416e814d095d01660fb822d02960162135c11b04d5086e20d81b1084d08560fc821b01b20a4410a416382c605720e0c2690381091e0fb824684bb04e412e428b84420a2c25a429f853e01620a5c217059e0b341638283049a1244113823b029612b2027c0bb009e02da1adc13b08010176167828300b90d660d8829c858304ec13542b98922024a15bc10b04ad02ae05582c0823f047c15b4271827609c20e0c2010381082610482b885430124250421984320634112415582aa074c15042b1831e07e411440cf8446033a0adc1d902b5033e02480ce83e3088c0f8424b81fa12ec125423f83ee08fa051c13d0442028c260428983b610fa13ec03904f9012e07c804a83c3124413e40938276024a08cc119072e048c1ad406d872a035c1dd405180a201b2090c2b107aa046c1bc41198242047c1bc4093844212aa025c119012500de14482db03c1001601b804b00090ac6091811d06c10426158810885a7037406d837a825b04b408241f1842207c214dc2830535032e07c80ca8573003c00681ce856f027c06b82148563029c09942af80de01e2148c2b7045102260068009011105be0b78228842b00fc10380b883ab086c113413f827e125a074c1f503aa085414881c080af015c074418383f602e204ec1cf013a023a021c223030500ee01d804284cf099c156427181b609c202ec21b00b90a0625f84ac84e3085c0fa84ad03b60aba137c09f09310416053810484d7088406d828f04bd090e1588226843f049c04f80d9073207b624c828105a506160c284bb0939072e0758111098901760fb805c830f049c1ac415b843e056a0a7c2230092034a065c10d01b604dc0a78066818707b40f7818680bb036c1134047808e0174137409b8416127a044c0c303d2032a030c09b0111001e003806080cf043409b806480b308b412340398272090a008c0390021004e033805900250186135827100c103260068009019103fe16c828701fd02b61f081b107c50226044808e80d702b4082406380d6018a04ec1cf013a072a0e1c2b904b1056e0e1815a898f0b3c141822484af083c0d48256842b075410a84c683c312ac0f080fc856308ec12682b0898f07ec06e8226829f0a8c0a744c5814203f2261c1d303d50abe25782dc85230a4415744bf897e0b6a15bc281056d12be1418226830b08d408a8246815312bc112408782ce088c043402f81520612015c02f0055021e10981f080a7014c073802f010d12c60fb84b084eb07dc11a811d048d09be13a826e85170a2c121c491095508ae121822b03ca0b74255422b84561306255849b01f912c6258823e897f093411d40478072011a13ac27500250d76090835c86b304a408e83588973097c14bc2970379129e25381c6849308b4124402b8056039a254c13f01560422129c211025a094a0e0c08d046e070224ec11500c91006110825e83e302940f84205846a08142004495840a08fa1dec22107791006093824a877f04a411a8248803b007413742d5845a080a161c0af05850b2e01581908583088c0f842bf83fa08cc11f42bd833606ea15cc4a7048d0ad61048250856702ac06942a18412072a14fc2610579080e0d08203047d07ae10581590395074610781a904a106060cd8238815307ac0c0409384821252032c24305a901160e181d0808302a40494005800a0102009c01300c900460088044808f00440234061800e018212ec24104b909e6165827885230b2c1504275857209d2140c291050109ee14f827a83cb0ad40f24283856a0aca126c2c1057d0916160828281fb090c07e40ff848603fa080c243020108fe11f8244849708fc12641c7847e092a0e0c1c1038d031605380c48757088c254405f8016017a0aec01b02b9010e004804280c7002c031408f801a023a1ccc23f09390df61cc837d075603641c5437d81b603741be439988020efc06b83988933080404680b6859312e416442ab847e0aaa123c23f048d09fe15a827e8927124c0a84249847e092216ac0a309310aae12382ab05a90a5615a829485470a141454269856a0a8a0e8c21d03a1007615c8269003912f620881b5082d105620f81af08290b160d881b3081d09b6162826c80ab0154043406d80da021a152c2b505490b5616a84aa89770a14163403380ae064401980e889730b2c14c44b7843a09620adc15b03a112d609082a981ae054a135c26b00390a7610b825883cb0aa40f2426184c20b220c1c0490305097e120825e84c7063c0de40af84c60a72039c0af00e603960a0810881c70504083402d81ca00b407140938126034a0b5c16b02d2000a153c241048a129c12dc241043a096a133c267054e0792259c0a705ad0316096821101890a4e15a82928963089c16482cb055d12be24882ac895b085c255c24104b512a602480ab02860342253c2ab05a90b5e0a0810484b3090412c42ab85ae0b1a135c2ab04d50246006809b01120242252c053010d128e05381f080bf017c03144a18446061a142c2d7050907260e0823704020722147c2e102a60996132828e852f124414b449f82b2073a24ec235040a049c123449b85b20a1e1658286893303ac07e4497815604120e4c08d039108f60cd823101f208f224ac0d7044204ec0a7825b09270a2c248c2d705a9123e08f803f00f11236015802f01d1) (q (ReplayFast.packedGroup 6 0x4e41e6823101f210940ec82808197025c000404583ee08b410b824703860b3c16682a5049a07640228197047101d621680750202110203ac249058e124414e842680db032c0364065827a01d403240ff827203fc12f410f86b6078408f40df8352037a080c21704b20404215410d81761212083c1ab0052122a080c1f7094d022e10d844280c30184045814e81fb022412f40f586ca068c1f64039880600e41c6402380460da41c58125078903ce08c83ff071204ac1b3406d80da0ff2078c1a5086903be0d1840681db06941df40cf819e04e409e83a8819f0f6c09d83a080eb126c03a4007859e001c0e0405983f6016201cc1f90071031e09d828a8123031c04880ce81cf115c23e80ed08e103860d283b681930dbc064836c8013002409840d788ba011c231407780ee11aa014c02901ad037e0b3820f02f1035e12d836e8053090c01481a70809034e089812907b9017e02f81090261017606d805c81a30a6c11440cd8852076414440cb85a60e2406c83a6819306c41bb40c381860f4a008c0e10021023e0fc8283052605cc0aa82248117022c047405d826e043402e401980320e3a062c09f031e085200cc39303620e3200bc017003203d2061c3cd03620f2a05dc28f082a10b205bc18f052d02ce09d8493012500461418295031a086406f817f02fa057c00840a981d6043407e40a3837a0b240e3406980e2041a01cc2170142037409c810f007201a411582ad02dd00c601882ca8133051c0a281ef0002025c0a7408d836210aa044c21d042e0ef203ac13d080101a6050821701ba09f40c1405d82a60a8c032405981b20752027c1f7094e0d62014c24308550006000816a800700040014027827609aa012c12b024e0d8a011c0230256048c094837e8047061c1ae8356802b012411181430565001e08880a101d6023411b8201059e0b34163826904fe091414281c9016e013c05d80f101e604040b0809900ea01a4003400f80ba09d2006c0d904dd00261288211025d00061a0800901460024014833d0002008c01380e7004a003c00680c505da012c180400980520cf40008023004e039c0128209001e0024006827100b2005406282eb00960bfa02cc029001e0cf413880250412032c17f4029867a02a416e82830002008c01380e7004a08240078221001a0c5418981f503b6089c06c82e50112031417d802902160162054c00f01260c42051c00f06160c0402c811305c500960048353001e009406d8316804b028c0048355004a009c18b830501f603e423a40a38002008c01380e680b303ac0514029801e00241868307002a0be411780f9029208ea004c0090669003e00082f280130024163849101520d641964009801203440cf80a9001a08fc15f823505fa026c17f4009866a002416780b3040500260118029015205b40c88009066a063c225800f090e05c4006846f088a085c068819f00b207dc120800105060794112822903a607140e682f5019a12b202cc18f03ee0004006800f05ba0b641418261044a08a402c81c703a6035408581cd01120bd406c82ea816b06840c7848881530c0411a800105ee088405a834904060b1c24880a9066502d605a800d063e0c04176809b04260d3c0fe80c300020bdc09d8314818708d400082f704420614155830b0216029c06440b58002003417b831f06020c5404f809b023a0e6406b81ed069d02ce1168235060502a60d8825880b308cc101400b8272072a000c05901520c6c005833d045e0d040128023004e00a4000831d03ae12dc16d824d03020c62054c33506820cf400580250046009c0148001067607fc10b81db031e02a414e400b818601641a0824100460024006800f0052002c21483510642073c0f9820d0866064405982ee8017030c02c834100460024006800f0052002c1a3831b0412073c1a580d103ce08341a48191045a067c17482170962125406a82c7016a12440c5829d065206b4021400b8682030c02c8023001200340078029067208240e780d103e608340c8819f00160c8c173831f045a125410b84b1059a0b1c06a824d092202d411c81b90539002e1208009001a003c069800b06a602ce10b818f089611bc2438445044a05c405982668017002c007822d05aa0b3412682390332064a069c2f105da0b5410b818f098d030e006800f03a607341a8834f03b20d3202cc059067a003404d833b03b60ce202cc33d001a009c014809b03ba11cc0058459018601641a9834f03fa034c1804059801a11cc005845901860cfc1a081f700b20bec069c22d01de03b408a40c38016003c06140d18016003c0ca40c38352065201ac1f7038d00561848209061d000600a80350002030a017c0490446051406980d08003012400081ad02ba051c01781670321034e0f781468187005401a80c3002a0d0401a40c3866a06cc192401b83ee0a9a00ac345002a0c9c0da8330802b006c00c8015035a088c061814501a5016e03884a8800f016c003429188220694209428f858a12f212dc37503420daa121c1a3034a102a0b1c41706da069420e401d851e096a008c01d0021045614f823a81e303ac08a80f080ef115403b8446829b04ec06d8478816b11ec23780b5089504260848106829704cc09f414985720aea0a3c04302c60a8202cc22d03ee085c02c814b028e0524121414b80b2) (ReplayFast.packedGroup 6 0xe00280030795001600680010052000c01980050246013c1e7400580020f44001c00d000200a408d80050266005c002800d000200a400181ad0362006405d8331083a0e6406382c7075a0a14025800b0159000e000800d000a04cc08d80290026006c0d283bf05a202bc13d81bd0312050403980e305ae01ac034806f03d207bc03c803d02ee055c0048002803700340008029000a04cc009811b027e00b2009c013034a0efc163849104ba0f840d2811b009e0f92009c11b090a119c042847f02720f9a002c0010052001412180130362107420181ab0436005623580310169004e0008029000a005405382430356041c235807f01c9001600a800d000200a41098005036202ec20e8163005608d41d68419043604ec00d4005801a000408d821302da00540098163000a00ac00e83bf058e124407e84b702760eba00ec3b105821082009c00d000200a4109816d002a007402d80130056022412c82d904c203b421c4013801a046c00a8005814e06dc008846d01ca02c4038807d00f6018c229845f08ae004c139826d000a1134060805101cd00760d280f106b20b6c126823d0871005600680010262046c0148015002f06ac1218482802b003408d800d000204c401484670022021c0298477002a106c06d83ac802b119c0d88485010a11fc09d8139019e038402783a2802306dc0864001800200a2004c021003e03ec00b400180220f4c0088437001a046c0088009000207441dc825300d900060068011001207440a18345002a06b40008414802b10340c780230286046c0de829904f204b4254803f055d004600883cb00220f3c00880c3001a00541ac82dd0506085c1cf82c101b6042c1588257078d0056008800d0012050c1ac82dd0506085c096838101ba07ec1588229078e0634107802b07910046008841b0022003408d8009002a06b405d8331003a0eb40a18001875604b4000401d8276036c00e401580120044006802703a20eb40a18025042e04b4201838d040e03740c780408023003400481b10022074400a802f076a101c0a0812d021e0e42017c1b1028601bc0778407025a0e442478277092212dc2184015823612a41da8141025a0052008c00d06b20b6c126823d03a200ec0d184088013002420f8009083600d41e583e1001a046c012821702720174008840300720eb40c781f100b212e40b4828d035a054c06a802e806b00241e5800907c2003408d8009027201740088167075a07c41c680dd003b007420c401180ba04e4075811b042e02ec07f825f05ba0b64170832f0656103c1438265015205440088152806300c402a401183be078c07b8010801300241e981d1001210dc011800d081a10ec0c7819b037e0b0c11e4009801a074401a8009033e011408d80eb027200dc126823d086600ee01d84088013002412a405b847a0b0c15e4059852607e40c781f102ca05d401e8283014a0844158808f01aa0242022c3e500760f7a020c0d1037900d601a83cf078e00ee0d880b706b100d60d183c6801b00341f840258346100a006c3fb005200340e88024801b0f0c1f883f9001a00a41fb8129034a06bc0fb818d0145003600683ee806706941e8402383461032006c3f1006a00a41fd80330046083c0b3805b07ee085c1ac82dd04fe0a0c006837f073a07ec06c8229031200ec15b805e807700f406f400d86b20b74141827f070e0e94092800d00b2130c1fa4023804600ec1fc402d805a0df423b403b834a013c1fb403580520fec019803504a6059c0f881b1007500d601a810b00820f1425980d28083042c094811709660f0201ac02907f606c40198035010e00ea01ac2130362059c055808904b20b6413083f9034a00d201dc3d900760e92019c3f107f600a4012c3f7036203d41ac82df015e098c1f64007804a015c1f4843d07260f4c1a1843701d6028411a81f7040a092c1678135050601141dc80490446001c2178033013601040304045843e011402c403f807e0e4a012c065004a04a41c2406d872610dc062840c80b702ac097825680af069421e401581260b84132813b0166054c03680db086603e41c14001805a016c00a8095012e015c000403f807e1032000c0010085012e0a0810900e20eac111813f013204cc0b480bf0945003e025800e80db04ec154404583a6011201ac3bf006a0f3a032c3d7024a0e6a01cc039083d017e0fd80d9013e02e201cc03907e100ee01d83c28097074c0ed804583d610ba01dc11300c900ce105803280530dbc014842c8067056404e40298052109a015c167015500a61e68029022200ac1c783f309520ecc025842880530f340888029027e00ac01483f3071e0374092802d08ed00a601481d100560e3c088802907e603740228033084a03a415a8422806700ec038824f066e101401f8449091a129401984690316104400a80cb01550116088802b00da00b408183f308f204ec1d9402b8052094c0884029805200ac0a58110805700a40798133005a01b423b4029882e04440a0810507e600a42148045033e109c015808701760a4414e82dd054a056c212402b876605340158053017a017c03b404588520484022807503a6022c0f580cc808b048402280870176040421340458856109c1e6800f076500a61f98121005210a403a808b011a0114212411187c610b4214842707e6))) (q (ReplayFast.packedGroup 3 0x542064009886e0d1421e804b0772003c21d4007800200a40018057000e0efc16880af057a10ea003c003000210f2002c001001a00a40018057023604c4002841507d210f41df82c7050a019c1dc80070356120a003c087000d00160068001026200a40018057023610f41df82d1015e06ec0de819d000a05ec00481ab09021194041807f0102113c230845b009a011a004c00d000200a4001843d00ae0efc1638285001204c408d83b908ce019c02983eb01b611da004c00d000200a40018131023610f402b83bf05a202bc00281bd0376059c0c48043009205ec0ce813108ce114403f8081009a035a002c11b0021) (q (ReplayFast.packedGroup 1 0x12dc0008370801300041b9400780020d7a002c00106ed000e064800180060f4c001841f00020034014800300ae001400381ad082a10f421b80090356) (ReplayFast.packedGroup 0 0xe00240008365000600041b6800106de001411e82bb0922))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9931 : (runProg 5 (evenMask 217) (s9931,get4 s9931 0) p9931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h45 h64 h78 h79 h90 h91 h96 h106 h109 h112 h120 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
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
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u128 := (R (R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124) u127 127)
  have good : Claims4 f s9931 := ⟨⟨⟨⟨⟨(R u65 Z23 65),(R u53 Z2760 53),(R (R Z5648 u96 96) u120 120),(R u65 Z23 65)⟩,⟨(R u79 Z738 79),Z3534,Z7763,(R u79 Z738 79)⟩,⟨Z1472,(R (R Z4298 u90 90) u120 120),Z1472,Z1472⟩,⟨Z2025,(R (R (R Z5080 u45 45) u90 90) u109 109),Z2025,Z2025⟩⟩,⟨⟨(R u68 Z162 68),(R u53 Z2821 53),(R (R Z5812 u107 107) u120 120),(R u68 Z162 68)⟩,⟨(R u53 Z1032 53),Z3776,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1515,(R Z4502 u124 124),Z1515,Z1515⟩,⟨Z2362,(R Z5231 u120 120),Z2362,Z2362⟩⟩,⟨⟨Z251,(R u57 (R u53 Z3116 53) 57),(R (R Z5848 u112 112) u120 120),Z251⟩,⟨Z1119,Z3861,Z1119,Z1119⟩,⟨(R u91 (R u79 Z1591 79) 91),(R (R (R Z4646 u45 45) u109 109) u127 127),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5327 u90 90) u96 96),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z462 u42 42),Z3331,Z7358,(R Z462 u42 42)⟩,⟨Z1202,Z3886,Z1202,Z1202⟩,⟨(R u4 Z1834 4),(R (R (R Z4792 u78 78) u90 90) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),(R (R (R Z5551 u45 45) u107 107) u109 109),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u117 Z2784 117),(R (R (R Z5684 u45 45) u109 109) u124 124),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z840 65),Z3593,(R (R Z7839 u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R (R Z1499 u89 89) u125 125),Z4398,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2030,(R (R Z5120 u96 96) u112 112),Z2030,Z2030⟩⟩,⟨⟨(R u68 Z167 68),(R Z2883 u64 64),(R (R (R (R Z5820 u45 45) u109 109) u112 112) u124 124),(R u68 Z167 68)⟩,⟨(R u117 Z1062 117),Z3806,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1519,(R Z4526 u112 112),Z1519,Z1519⟩,⟨(R u106 Z2391 106),(R (R Z5243 u96 96) u120 120),(R u106 Z2391 106),(R u106 Z2391 106)⟩⟩,⟨⟨(R u79 Z327 79),(R Z3181 u64 64),(R (R Z6828 u64 64) u128 128),(R u79 Z327 79)⟩,⟨Z1127,Z3874,Z1127,Z1127⟩,⟨Z1608,(R (R Z4658 u112 112) u120 120),Z1608,Z1608⟩,⟨Z2585,(R (R (R Z5365 u45 45) u90 90) u109 109),Z2585,Z2585⟩⟩,⟨⟨(R u4 Z560 4),Z3353,(R (R (R Z7478 u16 16) u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z4162 u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u117 Z1909 117),(R (R Z4836 u78 78) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2741 117),(R (R (R Z5565 u45 45) u109 109) u127 127),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u117 Z2788 117),(R (R (R Z5725 u45 45) u109 109) u112 112),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z914 u90 90),Z3620,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1505,(R (R (R Z4438 u45 45) u96 96) u109 109),Z1505,Z1505⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R (R Z5168 u45 45) u109 109) u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩⟩,⟨⟨(R u68 Z172 68),(R u57 Z2950 57),(R (R (R (R Z5828 u45 45) u109 109) u115 115) u120 120),(R u68 Z172 68)⟩,⟨Z1076,Z3828,Z1076,Z1076⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z4592 u45 45) u107 107) u109 109),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2407,(R Z5283 u107 107),Z2407,Z2407⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R Z7000 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1179,Z3878,Z1179,Z1179⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z4682 u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2634 u59 59),(R (R (R Z5395 u45 45) u90 90) u109 109),(R Z2634 u59 59),(R Z2634 u59 59)⟩⟩,⟨⟨(R u79 Z637 79),Z3417,(R (R Z7565 u64 64) u128 128),(R u79 Z637 79)⟩,⟨Z1310,Z4182,Z1310,Z1310⟩,⟨Z1931,(R (R (R (R Z4878 u45 45) u78 78) u109 109) u115 115),Z1931,Z1931⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R (R (R Z5617 u45 45) u96 96) u107 107) u109 109),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u53 Z2809 53),(R (R (R (R Z5791 u45 45) u107 107) u109 109) u115 115),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),Z3759,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1511,(R Z4478 u107 107),Z1511,Z1511⟩,⟨Z2242,(R Z5188 u120 120),Z2242,Z2242⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z3073 u59 59) u64 64),(R (R (R Z5835 u45 45) u109 109) u124 124),(R u1 Z186 1)⟩,⟨Z1100,Z3854,Z1100,Z1100⟩,⟨Z1557,(R (R Z4626 u45 45) u109 109),Z1557,Z1557⟩,⟨Z2459,(R (R (R Z5291 u45 45) u109 109) u127 127),Z2459,Z2459⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3232 u59 59) u64 64),(R (R Z7172 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1186,Z3882,Z1186,Z1186⟩,⟨(R u106 Z1755 106),(R (R Z4755 u78 78) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2671,(R (R (R Z5513 u45 45) u96 96) u109 109),Z2671,Z2671⟩⟩,⟨⟨(R Z676 u16 16),Z3452,(R (R Z7659 u64 64) u128 128),(R Z676 u16 16)⟩,⟨Z1407,(R Z4258 u90 90),Z1407,Z1407⟩,⟨Z1974,(R (R Z4887 u78 78) u112 112),Z1974,Z1974⟩,⟨(R u53 Z2756 53),(R (R (R Z5630 u45 45) u96 96) u109 109),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R u53 Z2761 53),(R (R (R Z5672 u45 45) u107 107) u109 109),(R u65 Z34 65)⟩,⟨(R u79 Z740 79),Z3566,(R (R Z7765 u64 64) u128 128),(R u79 Z740 79)⟩,⟨Z1476,(R (R Z4302 u90 90) u124 124),Z1476,Z1476⟩,⟨Z2027,(R (R Z5084 u90 90) u120 120),Z2027,Z2027⟩⟩,⟨⟨(R u68 Z164 68),(R u117 Z2848 117),(R (R (R Z5817 u45 45) u109 109) u112 112),(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),Z3780,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1516,Z4506,Z1516,Z1516⟩,⟨Z2363,Z5233,Z2363,Z2363⟩⟩,⟨⟨(R Z279 u78 78),(R u57 (R u53 Z3123 53) 57),(R (R (R Z5849 u112 112) u120 120) u127 127),(R Z279 u78 78)⟩,⟨Z1123,Z3863,Z1123,Z1123⟩,⟨(R u79 Z1593 79),(R (R (R Z4647 u45 45) u109 109) u127 127),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R (R Z5344 u45 45) u90 90) u96 96) u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z3337,(R (R Z7361 u64 64) u128 128),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z4034 u78 78) u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u68 Z1851 68),(R (R (R Z4798 u78 78) u90 90) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),(R (R (R Z5559 u45 45) u109 109) u112 112),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u117 Z2785 117),(R (R Z5685 u45 45) u109 109),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z843 65),Z3614,(R (R Z7850 u64 64) u128 128),(R u65 Z843 65)⟩,⟨Z1500,(R Z4406 u120 120),Z1500,Z1500⟩,⟨Z2033,(R Z5125 u96 96),Z2033,Z2033⟩⟩,⟨⟨(R u68 Z168 68),(R u57 Z2927 57),(R (R (R Z5821 u45 45) u109 109) u112 112),(R u68 Z168 68)⟩,⟨(R u117 Z1064 117),Z3823,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1520,(R (R (R Z4589 u45 45) u107 107) u109 109),Z1520,Z1520⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z5245 u96 96),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3182 u64 64),(R (R Z6873 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1128,Z3875,Z1128,Z1128⟩,⟨Z1611,(R Z4666 u112 112),Z1611,Z1611⟩,⟨(R (R Z2607 u113 113) u122 122),(R (R (R (R Z5382 u45 45) u90 90) u107 107) u109 109),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩⟩,⟨⟨(R u68 Z583 68),Z3355,(R (R (R Z7485 u16 16) u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R u57 Z1242 57),Z4166,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u117 Z1913 117),(R (R (R Z4841 u45 45) u78 78) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2744 117),(R (R Z5583 u120 120) u127 127),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u117 Z2789 117),(R (R Z5730 u45 45) u109 109),(R u4 (R u1 Z90 1) 4)⟩,⟨Z944,Z3675,Z944,Z944⟩,⟨Z1506,(R Z4446 u96 96),Z1506,Z1506⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R (R Z5171 u45 45) u109 109) u127 127),(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩⟩,⟨⟨(R u68 Z173 68),(R u57 Z2951 57),(R (R (R (R Z5832 u45 45) u109 109) u120 120) u124 124),(R u68 Z173 68)⟩,⟨Z1082,Z3829,Z1082,Z1082⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R Z4606 u107 107) u120 120),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2409,(R (R (R Z5285 u45 45) u109 109) u112 112),Z2409,Z2409⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z7035 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1181,Z3879,Z1181,Z1181⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z4714 u120 120),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2666,(R (R (R (R Z5396 u45 45) u90 90) u109 109) u127 127),Z2666,Z2666⟩⟩,⟨⟨(R u79 Z639 79),Z3424,(R (R Z7566 u64 64) u128 128),(R u79 Z639 79)⟩,⟨Z1313,(R (R Z4222 u45 45) u109 109),Z1313,Z1313⟩,⟨Z1945,(R (R (R (R Z4880 u45 45) u78 78) u109 109) u124 124),Z1945,Z1945⟩,⟨Z2753,(R (R (R (R Z5625 u45 45) u96 96) u109 109) u112 112),Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u53 Z2810 53),(R (R (R (R Z5792 u45 45) u107 107) u109 109) u120 120),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),Z3761,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1512,(R Z4486 u112 112),Z1512,Z1512⟩,⟨Z2248,(R Z5192 u127 127),Z2248,Z2248⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z3074 u59 59) u64 64),(R (R (R (R Z5836 u45 45) u109 109) u124 124) u127 127),(R u65 Z206 65)⟩,⟨Z1101,Z3858,Z1101,Z1101⟩,⟨Z1562,(R (R (R Z4634 u45 45) u109 109) u120 120),Z1562,Z1562⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z5294 u112 112) u120 120),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3233 u59 59) u64 64),Z7253,(R u1 Z392 1)⟩,⟨Z1191,Z3883,Z1191,Z1191⟩,⟨Z1782,(R (R Z4761 u78 78) u112 112),Z1782,Z1782⟩,⟨Z2677,(R (R Z5517 u96 96) u120 120),Z2677,Z2677⟩⟩,⟨⟨(R u79 Z732 79),Z3456,(R (R Z7677 u64 64) u128 128),(R u79 Z732 79)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R Z4262 u90 90) u96 96),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨Z1977,(R Z5066 u112 112),Z1977,Z1977⟩,⟨(R u53 Z2757 53),(R (R (R (R Z5631 u45 45) u96 96) u109 109) u127 127),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u53 Z2762 53),(R (R (R Z5680 u45 45) u109 109) u112 112),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u79 Z741 79),Z3589,(R (R Z7767 u64 64) u128 128),(R u79 Z741 79)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z4306 u90 90),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2028,(R (R Z5087 u90 90) u127 127),Z2028,Z2028⟩⟩,⟨⟨(R u68 Z165 68),(R Z2880 u64 64),(R (R (R (R Z5818 u45 45) u109 109) u112 112) u115 115),(R u68 Z165 68)⟩,⟨(R u117 Z1053 117),Z3789,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1517,(R (R Z4522 u45 45) u109 109),Z1517,Z1517⟩,⟨Z2364,(R (R (R Z5239 u45 45) u96 96) u109 109),Z2364,Z2364⟩⟩,⟨⟨(R Z302 u15 15),(R Z3179 u64 64),(R (R Z6669 u64 64) u128 128),(R Z302 u15 15)⟩,⟨Z1124,Z3868,Z1124,Z1124⟩,⟨(R u91 (R u79 Z1596 79) 91),(R (R (R Z4648 u45 45) u109 109) u127 127),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2576,(R (R Z5350 u90 90) u96 96),Z2576,Z2576⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3339,(R Z7449 u16 16),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z4138 u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z1871,(R (R (R (R Z4830 u45 45) u78 78) u96 96) u109 109),Z1871,Z1871⟩,⟨(R u53 Z2736 53),(R (R (R Z5562 u45 45) u109 109) u120 120),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u117 Z2786 117),(R (R (R Z5686 u45 45) u109 109) u127 127),(R u68 (R u65 Z64 65) 68)⟩,⟨Z882,Z3617,Z882,Z882⟩,⟨Z1501,(R Z4410 u124 124),Z1501,Z1501⟩,⟨Z2038,(R (R (R Z5157 u45 45) u107 107) u109 109),Z2038,Z2038⟩⟩,⟨⟨(R u68 Z169 68),(R u57 Z2947 57),(R (R (R (R Z5822 u45 45) u109 109) u112 112) u127 127),(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),Z3826,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1535,(R (R (R Z4590 u45 45) u107 107) u109 109),Z1535,Z1535⟩,⟨Z2401,(R (R (R Z5277 u45 45) u107 107) u109 109),Z2401,Z2401⟩⟩,⟨⟨(R u4 Z341 4),Z3183,(R (R Z6882 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1131,Z3876,Z1131,Z1131⟩,⟨Z1617,(R Z4674 u115 115),Z1617,Z1617⟩,⟨(R (R Z2610 u113 113) u122 122),(R (R (R (R Z5390 u45 45) u90 90) u109 109) u112 112),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩⟩,⟨⟨(R u68 Z589 68),Z3373,(R (R (R Z7487 u16 16) u64 64) u128 128),(R u68 Z589 68)⟩,⟨Z1302,(R Z4174 u120 120),Z1302,Z1302⟩,⟨Z1924,(R (R (R (R Z4868 u45 45) u78 78) u107 107) u109 109),Z1924,Z1924⟩,⟨(R u117 Z2745 117),(R (R (R Z5590 u45 45) u96 96) u109 109),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u53 Z2807 53),(R (R (R Z5731 u45 45) u109 109) u127 127),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z948 91),Z3684,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1507,(R (R Z4454 u96 96) u120 120),Z1507,Z1507⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R Z5174 u112 112) u120 120),(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩⟩,⟨⟨(R u68 Z174 68),(R u57 Z2953 57),(R (R (R Z5833 u45 45) u109 109) u120 120),(R u68 Z174 68)⟩,⟨Z1088,Z3830,Z1088,Z1088⟩,⟨Z1553,(R (R (R Z4622 u45 45) u109 109) u112 112),Z1553,Z1553⟩,⟨Z2418,(R (R (R Z5288 u45 45) u109 109) u120 120),Z2418,Z2418⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z7081 u16 16) u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1182,Z3880,Z1182,Z1182⟩,⟨Z1712,(R Z4722 u124 124),Z1712,Z1712⟩,⟨Z2667,(R (R Z5401 u90 90) u112 112),Z2667,Z2667⟩⟩,⟨⟨Z657,Z3425,(R (R Z7642 u64 64) u128 128),Z657⟩,⟨(R u91 (R Z1388 u89 89) 91),Z4230,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z1948,(R (R (R Z4881 u45 45) u78 78) u109 109),Z1948,Z1948⟩,⟨(R u53 Z2754 53),(R (R (R Z5626 u45 45) u96 96) u109 109),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u53 Z2817 53),(R (R (R Z5794 u45 45) u107 107) u109 109),(R u4 Z158 4)⟩,⟨(R u68 Z1012 68),Z3762,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1513,(R Z4494 u115 115),Z1513,Z1513⟩,⟨Z2249,(R (R Z5195 u90 90) u96 96),Z2249,Z2249⟩⟩,⟨⟨Z228,(R (R Z3075 u59 59) u64 64),(R (R (R Z5837 u45 45) u109 109) u127 127),Z228⟩,⟨Z1116,Z3859,Z1116,Z1116⟩,⟨Z1568,(R (R (R Z4638 u45 45) u109 109) u124 124),Z1568,Z1568⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z5303 u115 115) u120 120),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3234 u59 59) u64 64),(R (R Z7256 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1197,Z3884,Z1197,Z1197⟩,⟨(R (R Z1815 u107 107) u115 115),(R (R (R Z4786 u78 78) u90 90) u96 96),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z5519 u96 96),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u79 Z733 79),Z3527,(R (R Z7731 u64 64) u128 128),(R u79 Z733 79)⟩,⟨Z1469,(R Z4266 u90 90),Z1469,Z1469⟩,⟨Z1998,Z5071,Z1998,Z1998⟩,⟨(R u53 Z2758 53),(R (R (R Z5634 u96 96) u112 112) u120 120),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u53 Z2763 53),(R (R (R Z5683 u45 45) u109 109) u120 120),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z3591,(R (R Z7807 u64 64) u128 128),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z4370 u96 96),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2029,(R (R (R Z5119 u45 45) u96 96) u109 109),Z2029,Z2029⟩⟩,⟨⟨(R u68 Z166 68),(R Z2881 u64 64),(R (R (R (R Z5819 u45 45) u109 109) u112 112) u120 120),(R u68 Z166 68)⟩,⟨(R u117 Z1058 117),Z3801,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1518,(R (R Z4524 u45 45) u109 109),Z1518,Z1518⟩,⟨Z2368,(R (R Z5240 u96 96) u112 112),Z2368,Z2368⟩⟩,⟨⟨(R Z303 u15 15),(R Z3180 u64 64),(R (R (R Z6792 u16 16) u64 64) u128 128),(R Z303 u15 15)⟩,⟨Z1125,Z3873,Z1125,Z1125⟩,⟨Z1607,(R Z4650 u112 112),Z1607,Z1607⟩,⟨Z2582,(R (R (R Z5355 u45 45) u90 90) u109 109),Z2582,Z2582⟩⟩,⟨⟨(R u4 Z548 4),Z3341,(R (R (R Z7452 u16 16) u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R (R Z1233 u96 96) u120 120),Z4142,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u117 Z1900 117),(R (R (R Z4831 u78 78) u96 96) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2740 117),(R (R Z5564 u45 45) u109 109),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u117 Z2787 117),(R (R (R Z5717 u45 45) u107 107) u109 109),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z911 u90 90),Z3619,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1502,Z4414,Z1502,Z1502⟩,⟨Z2044,(R (R (R Z5165 u45 45) u109 109) u112 112),Z2044,Z2044⟩⟩,⟨⟨(R u68 Z171 68),(R u57 Z2948 57),(R (R (R Z5827 u45 45) u109 109) u127 127),(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),Z3827,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z4591 u45 45) u107 107) u109 109),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2406,(R (R Z5280 u107 107) u115 115),Z2406,Z2406⟩⟩,⟨⟨(R u4 Z346 4),Z3204,Z6997,(R u4 Z346 4)⟩,⟨Z1178,Z3877,Z1178,Z1178⟩,⟨(R Z1628 u64 64),(R Z4678 u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2611 u113 113) u122 122),(R (R (R (R Z5393 u45 45) u90 90) u109 109) u120 120),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩⟩,⟨⟨Z599,Z3385,(R (R Z7556 u64 64) u128 128),Z599⟩,⟨Z1305,(R Z4178 u124 124),Z1305,Z1305⟩,⟨Z1928,(R (R (R (R Z4876 u45 45) u78 78) u109 109) u112 112),Z1928,Z1928⟩,⟨(R u117 Z2751 117),(R (R (R Z5600 u45 45) u96 96) u109 109),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u53 Z2808 53),(R (R (R (R Z5789 u45 45) u107 107) u109 109) u112 112),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z954 91),Z3758,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1510,(R Z4462 u96 96),Z1510,Z1510⟩,⟨Z2194,(R Z5176 u112 112),Z2194,Z2194⟩⟩,⟨⟨(R u1 Z176 1),(R u57 Z2955 57),(R (R (R (R Z5834 u45 45) u109 109) u120 120) u127 127),(R u1 Z176 1)⟩,⟨Z1098,Z3832,Z1098,Z1098⟩,⟨Z1555,(R (R (R Z4624 u45 45) u109 109) u112 112),Z1555,Z1555⟩,⟨(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127),(R (R Z5290 u45 45) u109 109),(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127),(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z3209 u122 122) u125 125),(R (R Z7171 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1184,Z3881,Z1184,Z1184⟩,⟨(R u106 Z1743 106),(R (R Z4752 u78 78) u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2668,(R (R Z5417 u90 90) u127 127),Z2668,Z2668⟩⟩,⟨⟨Z670,Z3451,(R (R Z7651 u64 64) u128 128),Z670⟩,⟨Z1406,(R Z4238 u120 120),Z1406,Z1406⟩,⟨Z1973,(R (R (R (R Z4882 u45 45) u78 78) u109 109) u127 127),Z1973,Z1973⟩,⟨(R u53 Z2755 53),(R (R (R (R Z5628 u45 45) u96 96) u109 109) u120 120),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u53 Z2818 53),(R (R (R (R Z5795 u45 45) u107 107) u109 109) u127 127),(R u68 Z161 68)⟩,⟨(R u53 Z1027 53),Z3763,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1514,(R Z4498 u120 120),Z1514,Z1514⟩,⟨Z2348,(R (R (R Z5200 u45 45) u90 90) u109 109),Z2348,Z2348⟩⟩,⟨⟨Z248,(R u57 (R u53 Z3110 53) 57),(R (R Z5838 u112 112) u115 115),Z248⟩,⟨Z1117,Z3860,Z1117,Z1117⟩,⟨(R u91 Z1590 91),(R (R Z4642 u45 45) u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z5308 u120 120),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3235 u64 64),(R (R Z7291 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1200,Z3885,Z1200,Z1200⟩,⟨(R u4 Z1828 4),(R (R (R (R Z4791 u45 45) u78 78) u90 90) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),(R (R Z5524 u45 45) u109 109),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u79 Z735 79),Z3531,(R (R Z7740 u64 64) u128 128),(R u79 Z735 79)⟩,⟨Z1470,(R Z4290 u90 90),Z1470,Z1470⟩,⟨Z2001,(R (R Z5075 u90 90) u96 96),Z2001,Z2001⟩,⟨(R u53 Z2759 53),(R (R Z5636 u96 96) u112 112),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9931 ok9931)
