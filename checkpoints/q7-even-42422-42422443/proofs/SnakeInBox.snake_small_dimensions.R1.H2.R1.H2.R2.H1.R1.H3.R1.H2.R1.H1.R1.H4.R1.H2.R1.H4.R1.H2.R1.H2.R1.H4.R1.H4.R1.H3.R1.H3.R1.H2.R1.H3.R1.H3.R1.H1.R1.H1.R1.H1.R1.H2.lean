import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s25766 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 127005338427555) (lf 16107602032) (lf 127005338427555) (lf 127005338427555)) (node (lf 1728659) (lf 2056248) (lf 1728659) (lf 1728659)) (node (lf 132507192074417) (lf 747687702123823140) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1384593) (lf 139650057412734) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169870) (lf 119859250413626) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133398278171) (lf 91268860657676) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130791) (lf 12751192124) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 8855220876281263800364) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058262908952) (lf 139654889193596) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1876195) (lf 6493929535256949604372) (lf 1876195) (lf 1876195)) (lf 3244301)) (node (node (lf 120957017735308) (lf 1135002771930923054) (lf 120957017735308) (lf 120957017735308)) (node (lf 127008023044291) (lf 16845488142) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150666052578913616040) (lf 8191237156723686408214) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342661))) (node (node (node (lf 1204359) (lf 98967590330412) (lf 1204359) (lf 1204359)) (node (lf 7046897705) (lf 138550545711200) (lf 7046897705) (lf 7046897705)) (node (lf 14832672917) (lf 13288366150) (lf 14832672917) (lf 14832672917)) (node (lf 974947) (lf 7674638259462424887334) (lf 974947) (lf 974947))) (node (node (lf 13624270987) (lf 1105998) (lf 13624270987) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 9150566947541339553850) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1810525) (lf 7674512145478718750734) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933528) (lf 118760007204926) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12147957909) (lf 981879282806997036) (lf 12147957909) (lf 12147957909)) (node (lf 68723570860077) (lf 1135033558256894030) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003056068993060733092) (lf 7969786154746709934100) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490079)) (node (node (lf 6375563279) (lf 136351119769646) (lf 6375563279) (lf 6375563279)) (node (lf 13490512069) (lf 1022405086678351898) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 8560009910810986151962) (lf 1941675) (lf 1941675)) (lf 3178841))) (node (node (node (lf 1351813) (lf 95666571755566) (lf 1351813) (lf 1351813)) (node (lf 12550774955) (lf 1116994970222805046) (lf 12550774955) (lf 12550774955)) (node (lf 135804653084887) (lf 1044959923018727518) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056419) (lf 118758396592166) (lf 2056419) (lf 2056419))) (node (node (lf 783705509597364358) (lf 117656804573262) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 132503030833321) (lf 17046683726) (lf 132503030833321) (lf 132503030833321)) (node (lf 8523620447) (lf 720654009731645454) (lf 8523620447) (lf 8523620447)) (node (lf 114852565098911132447113276) (lf 8560262142076933308496) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825410069) (lf 139649520484396) (lf 3825410069) (lf 3825410069)) (node (lf 17114325167) (lf 1035953265466703968) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 127553281785876) (lf 1908841) (lf 1908841)) (lf 3457327)) (node (node (lf 11208532131) (lf 8855464071760653877294) (lf 11208532131) (lf 11208532131)) (node (lf 44535523139599) (lf 1022438072430329888) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389500973) (lf 127553684439066) (lf 8389500973) (lf 8389500973)) (lf 3490145))) (node (node (node (lf 204817) (lf 102266662068282) (lf 204817) (lf 204817)) (node (lf 97318390292645) (lf 136347495546934) (lf 97318390292645) (lf 97318390292645)) (node (lf 1777753) (lf 81373255860236) (lf 1777753) (lf 1777753)) (node (lf 2072821) (lf 120958090969136) (lf 2072821) (lf 2072821))) (node (node (lf 10805715087) (lf 1035953267681312868) (lf 10805715087) (lf 10805715087)) (node (lf 99517749035156) (lf 15435874400) (lf 99517749035156) (lf 99517749035156)) (node (lf 17047478486) (lf 936826793187835918) (lf 17047478486) (lf 17047478486)) (lf 1148555360443547838)) (node (node (lf 12550627467) (lf 98967724081198) (lf 12550627467) (lf 12550627467)) (node (lf 8338874188302428700867) (lf 1022425976460066828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136905372803303) (lf 747680005542428694) (lf 136905372803303) (lf 136905372803303)) (lf 3359035)) (node (node (lf 125905692598437) (lf 138550545711158) (lf 125905692598437) (lf 125905692598437)) (node (lf 12396644407632502259728) (lf 124805710282790) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523735087) (lf 104464342564896) (lf 8523735087) (lf 8523735087)) (lf 3408241)))) (node (node (node (node (lf 548871) (lf 3539325) (lf 548871) (lf 548871)) (node (lf 1035923583082487942) (lf 119858847760462) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698569923) (lf 124809468690492) (lf 14698569923) (lf 14698569923)) (node (lf 132507057660081) (lf 8191147092427720228900) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1646761) (lf 117656804573238) (lf 1646761) (lf 1646761)) (node (lf 105015240155307) (lf 131953878499386) (lf 105015240155307) (lf 105015240155307)) (node (lf 104576584825608357357895706) (lf 9395699724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781975) (lf 13959299132) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 837768498280611884) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 1135024762163740750) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 84672327663636) (lf 1876069) (lf 1876069)) (lf 3162383)) (node (node (lf 2214813711) (lf 8043618181331607306286) (lf 2214813711) (lf 2214813711)) (node (lf 1035945575462789254) (lf 1022425976996937748) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 892971) (lf 8191291199919214952470) (lf 892971) (lf 892971)) (lf 3342663))) (node (node (node (lf 1335435) (lf 94567060324396) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 1117018063994028132) (lf 11879653541) (lf 11879653541)) (node (lf 1098997070428668052) (lf 1022438075651555408) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 811059) (lf 936839987327336486) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 1106016) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 8855464078357723643962) (lf 1450033) (lf 1450033)) (node (lf 16980353243) (lf 675618013457858574) (lf 16980353243) (lf 16980353243)) (node (lf 1040507) (lf 127556100358206) (lf 1040507) (lf 1040507))) (node (node (lf 5838921751) (lf 7896044227642150830124) (lf 5838921751) (lf 5838921751)) (node (lf 34638576148527) (lf 8855419057754612645974) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563847118798918) (lf 936830091722686484) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244321)) (node (node (lf 10551960982613844508694) (lf 981880382318821422) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 14027399365) (lf 1022431474957811738) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 96767358402586) (lf 1958059) (lf 1958059)) (lf 3293529))) (node (node (node (lf 188423) (lf 95666571952174) (lf 188423) (lf 188423)) (node (lf 11745452171) (lf 14362001462) (lf 11745452171) (lf 11745452171)) (node (lf 122609976631447) (lf 5903597691702104670220) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859763) (lf 936845484885475376) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 126452897726542) (lf 1187857) (lf 1187857)) (node (lf 16174686377) (lf 126458199326806) (lf 16174686377) (lf 16174686377)) (node (lf 69825364451407) (lf 8560009904213916385294) (lf 69825364451407) (lf 69825364451407)) (node (lf 139105000063196) (lf 127557308317776) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 5973155865) (lf 963864884700430380) (lf 5973155865) (lf 5973155865)) (node (lf 12752126112) (lf 1135033558256894048) (lf 12752126112) (lf 12752126112)) (node (lf 66528037642343) (lf 8559982887014198624278) (lf 66528037642343) (lf 66528037642343)) (lf 3244337)) (node (node (lf 12013854883) (lf 9150620984139798331438) (lf 12013854883) (lf 12013854883)) (node (lf 43435743043599) (lf 15235022880) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484325) (lf 7674593220167616217120) (lf 16980484325) (lf 16980484325)) (lf 3359079))) (node (node (node (lf 598041) (lf 1474567) (lf 598041) (lf 598041)) (node (lf 130304007577741) (lf 1117012562409111606) (lf 130304007577741) (lf 130304007577741)) (node (lf 12691792317210438467608) (lf 82472767504396) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2007221) (lf 491576) (lf 2007221) (lf 2007221))) (node (node (lf 11879456909) (lf 1117019160485757030) (lf 11879456909) (lf 11879456909)) (node (lf 1098977826827436180) (lf 17046683744) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332690018385) (lf 104463134605326) (lf 53332690018385) (lf 53332690018385)) (lf 3416479)) (node (node (lf 10805797013) (lf 1080962878293278766) (lf 10805797013) (lf 10805797013)) (node (lf 1459221259681832964) (lf 1022439170599796748) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 136905372803301) (lf 7969741119849947774998) (lf 136905372803301) (lf 136905372803301)) (lf 3506491)) (node (node (lf 8412490009117514285188) (lf 963872586918969402) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027391120) (lf 15235072038) (lf 14027391120) (lf 14027391120)) (node (lf 16175194287) (lf 7674737335355692335136) (lf 16175194287) (lf 16175194287)) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 1080981570393604182) (lf 3288670247) (lf 3288670247)) (node (lf 14564352149) (lf 15235268670) (lf 14564352149) (lf 14564352149)) (node (lf 8892402629997261095088) (lf 11006345252) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1812045835) (lf 131950455947318) (lf 1812045835) (lf 1812045835)) (node (lf 131403519221927) (lf 102261024473146) (lf 131403519221927) (lf 131403519221927)) (node (lf 122610379350171) (lf 104463000387596) (lf 122610379350171) (lf 122610379350171)) (node (lf 13872496543863466164312) (lf 14898937916) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7748434236364146507923) (lf 981883686356729900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 1135026961187029070) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 107598678076771388835266596) (lf 7674566191972782178324) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277077)) (node (node (lf 4228128791) (lf 9150422825756193669166) (lf 4228128791) (lf 4228128791)) (node (lf 5973286983) (lf 16845537300) (lf 5973286983) (lf 5973286983)) (node (lf 811083) (lf 8191345243114743496726) (lf 811083) (lf 811083)) (lf 3211601))) (node (node (node (lf 1597603) (lf 1035922481355735084) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1135033562015170662) (lf 1400875) (lf 1400875)) (node (lf 48934106587207) (lf 15235416144) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056437) (lf 855775192826740774) (lf 2056437) (lf 2056437))) (node (node (lf 1206988890464952324) (lf 16107233392) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 11216124826914795094032) (lf 9298276008120105762874) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332690034767) (lf 8191029986742780477454) (lf 53332690034767) (lf 53332690034767)) (node (lf 2089211) (lf 8560262135479863541828) (lf 2089211) (lf 2089211))) (node (node (lf 963853893275631750) (lf 117659287601196) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216705583) (lf 1144031961552781398) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407277777063) (lf 7674701299961603538964) (lf 131407277777063) (lf 131407277777063)) (lf 3260709)) (node (node (lf 1318945) (lf 1135002771931119662) (lf 1318945) (lf 1318945)) (node (lf 15638077641) (lf 1022407286104293408) (lf 15638077641) (lf 15638077641)) (node (lf 1663147) (lf 104463939911706) (lf 1663147) (lf 1663147)) (lf 3440987))) (node (node (node (lf 1237127) (lf 1080959575597105157) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 15435874358) (lf 1417261) (lf 1417261)) (node (lf 135804653068439) (lf 639588116658765836) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389599349) (lf 999895880608219184) (lf 8389599349) (lf 8389599349))) (node (node (lf 5435957263) (lf 138547525812302) (lf 5435957263) (lf 5435957263)) (node (lf 3959873587) (lf 139652339056726) (lf 3959873587) (lf 3959873587)) (node (lf 6376054863) (lf 738668408241160206) (lf 6376054863) (lf 6376054863)) (node (lf 14093884496544902398014) (lf 127557845188696) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805780629) (lf 1026915279752134700) (lf 10805780629) (lf 10805780629)) (node (lf 12752126112) (lf 1022399588180606988) (lf 12752126112) (lf 12752126112)) (node (lf 66527500738601) (lf 7231844335302459260950) (lf 66527500738601) (lf 66527500738601)) (lf 3424567)) (node (node (lf 10773096719422698307588) (lf 102266661453878) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 100949364644900102929432590) (lf 124805576065060) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211047) (lf 882793492458700832) (lf 7584211047) (lf 7584211047)) (lf 3539303))) (node (node (node (lf 1187975) (lf 119858847760391) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907596) (lf 1117018059967332406) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16711885015) (lf 720652909951582220) (lf 16711885015) (lf 16711885015)) (node (lf 8121147447) (lf 13288128568) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 1144050653250650119) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930775) (lf 138553766936676) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332555800609) (lf 114358739402766) (lf 53332555800609) (lf 53332555800609)) (lf 3383707)) (node (node (lf 14832328853) (lf 837765192095285294) (lf 14832328853) (lf 14832328853)) (node (lf 1630279) (lf 1022399588314824718) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 8191147084731138834454) (lf 136904835899561) (lf 136904835899561)) (lf 3277117)) (node (node (lf 1368103) (lf 1116994974249844794) (lf 1368103) (lf 1368103)) (node (lf 131955422724240) (lf 1044959919931719728) (lf 131955422724240) (lf 131955422724240)) (node (lf 1144046262788341934) (lf 114359947362336) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 9060139013) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 1135026964945403994) (lf 3825541157) (lf 3825541157)) (node (lf 14832836757) (lf 1022435875957178438) (lf 14832836757) (lf 14832836757)) (node (lf 974965) (lf 118758262374436) (lf 974965) (lf 974965))) (node (node (lf 11476770955) (lf 102263641718842) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 8855401027962940342330) (lf 105015105872015) (lf 105015105872015)) (node (lf 9224371956933029675162) (lf 122055186694156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238745) (lf 108864402407486) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1220755) (lf 1135006073687605292) (lf 1220755) (lf 1220755)) (node (lf 1126004372998078634) (lf 139646433230926) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 128108474179749) (lf 8191102047635353419796) (lf 128108474179749) (lf 128108474179749)) (lf 3211543)) (node (node (lf 1812127759) (lf 119858445107246) (lf 1812127759) (lf 1812127759)) (node (lf 7047028805) (lf 1022431474689376278) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 127553416003606) (lf 1958125) (lf 1958125)) (lf 3359063))) (node (node (node (lf 303109) (lf 98967723819013) (lf 303109) (lf 303109)) (node (lf 3020251147) (lf 1144052855897833596) (lf 3020251147) (lf 3020251147)) (node (lf 103367511432038939215151126) (lf 15235481688) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056439) (lf 104464745218086) (lf 2056439) (lf 2056439))) (node (node (lf 1171471) (lf 16912523388) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 15301640270) (lf 11879702697) (lf 11879702697)) (node (lf 69825498701911) (lf 7674539167076483022862) (lf 69825498701911) (lf 69825498701911)) (node (lf 68726792364093) (lf 118760544075846) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214797335) (lf 126455380754476) (lf 2214797335) (lf 2214797335)) (node (lf 8523341879) (lf 1135026961187078234) (lf 8523341879) (lf 8523341879)) (node (lf 9076870068535266394278) (lf 114359142055956) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522861)) (node (node (lf 1319065) (lf 9298140893534214635566) (lf 1319065) (lf 1319065)) (node (lf 6107521091) (lf 1022424878290599968) (lf 6107521091) (lf 6107521091)) (node (lf 8389533805) (lf 8191345245313766752282) (lf 8389533805) (lf 8389533805)) (lf 3277149))) (node (node (node (lf 204807) (lf 1135002772669693998) (lf 204807) (lf 204807)) (node (lf 33538393350157) (lf 17046683702) (lf 33538393350157) (lf 33538393350157)) (node (lf 9076798002144061571222) (lf 5903624713299868942348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114405) (lf 108863462883376) (lf 16712114405) (lf 16712114405))) (node (node (lf 3288604689) (lf 125353386082400) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 136354072559706) (lf 12550824099) (lf 12550824099)) (node (lf 139652943790294) (lf 96766553096206) (lf 139652943790294) (lf 139652943790294)) (lf 140204310257855)) (node (node (lf 1269787) (lf 1144008871808598060) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 1022413881831981068) (lf 13624713411) (lf 13624713411)) (node (lf 108807751456828358694338600) (lf 8560009908611962896406) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211577)) (node (node (lf 99517413499043) (lf 119858847760438) (lf 99517413499043) (lf 99517413499043)) (node (lf 62128917192783) (lf 1022435873675477028) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735143) (lf 10737877024) (lf 8523735143) (lf 8523735143)) (lf 3457387))) (node (node (node (lf 1187973) (lf 126455917895782) (lf 1187973) (lf 1187973)) (node (lf 26941189316623) (lf 1135043453861691446) (lf 26941189316623) (lf 26941189316623)) (node (lf 16711885001) (lf 8191093036038052151308) (lf 16711885001) (lf 16711885001)) (node (lf 7986798679) (lf 999920069864292408) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422724115) (lf 6862972516317008347180) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730988573316399126) (lf 138554572243056) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12986944728738600517664) (lf 8560289127390813863950) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3260681)) (node (node (lf 14832377997) (lf 981880382318624814) (lf 14832377997) (lf 14832377997)) (node (lf 98531217785703672605851654) (lf 1022425976594284558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150666052579048063144) (lf 999881586957058070) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178821)) (node (node (lf 88859811084653856798556166) (lf 14362771542) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107586579) (lf 124808529051704) (lf 6107586579) (lf 6107586579)) (node (lf 13577312605488510992432) (lf 120957017227296) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3441021) (lf 548869) (lf 548869)) (node (lf 783718705347707014) (lf 16644472952) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14698602707) (lf 124807857881148) (lf 14698602707) (lf 14698602707)) (node (lf 132507191877809) (lf 7010510435711887654948) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1646737) (lf 102263641554998) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122137102) (lf 12483035194) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51133398212635) (lf 8191147079233580695564) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130775) (lf 13153894460) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 9150368781461153497132) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289750265880) (lf 981902372551442510) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1892579) (lf 675621311724306452) (lf 1892579) (lf 1892579)) (lf 3260685)) (node (node (lf 120956615032972) (lf 102266258800686) (lf 120956615032972) (lf 120956615032972)) (node (lf 963880284776317062) (lf 1022405086275698708) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909421) (lf 107762206408726) (lf 909421) (lf 909421)) (lf 3162439))) (node (node (node (lf 1335431) (lf 94567060127788) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 139650057355360) (lf 11342766245) (lf 11342766245)) (node (lf 1098999269854691524) (lf 15235334214) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 974931) (lf 8191147093527231856678) (lf 974931) (lf 974931))) (node (node (lf 11476885643) (lf 14362402902) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 9298140900131284402234) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 68725987057755) (lf 8191020979543525720078) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905708339416) (lf 8191345265104976052286) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1482901) (lf 94564442882092) (lf 1482901) (lf 1482901)) (node (lf 173726931304492) (lf 1135039055815114830) (lf 173726931304492) (lf 173726931304492)) (node (lf 9003074083391570215076) (lf 8117360107336654782484) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522847)) (node (node (lf 6375858203) (lf 138550143057966) (lf 6375858203) (lf 6375858203)) (node (lf 14027399367) (lf 124804904976410) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 87971265249306) (lf 1958115) (lf 1958115)) (lf 3211609))) (node (node (node (lf 1613957) (lf 837765192095219717) (lf 1613957) (lf 1613957)) (node (lf 11611234443) (lf 1135009369000722486) (lf 11611234443) (lf 11611234443)) (node (lf 122610110881943) (lf 15235530846) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 8191345251910836518950) (lf 2056403) (lf 2056403))) (node (node (lf 79174434898054) (lf 119855827861582) (lf 79174434898054) (lf 79174434898054)) (node (lf 11879686289) (lf 119861129461846) (lf 11879686289) (lf 11879686289)) (node (lf 52232909938767) (lf 7674566188674247294990) (lf 52232909938767) (lf 52232909938767)) (node (lf 1139548161054703836) (lf 118761215164496) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5972893717) (lf 981879282807193644) (lf 5972893717) (lf 5972893717)) (node (lf 140200551866543) (lf 1080989262411497568) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243941) (lf 5903651740395191353366) (lf 62129454243941) (lf 62129454243941)) (lf 3506479)) (node (node (lf 11476967587) (lf 9150611976940543574062) (lf 11476967587) (lf 11476967587)) (node (lf 52232238784583) (lf 1022439171941974048) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175177957) (lf 90170691190816) (lf 16175177957) (lf 16175177957)) (lf 3514795))) (node (node (node (lf 335889) (lf 102266661453831) (lf 335889) (lf 335889)) (node (lf 97318390292621) (lf 138546787237942) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287348809) (lf 6051207673089068548108) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549813) (lf 122057602613296) (lf 16980549813) (lf 16980549813))) (node (node (lf 11879456911) (lf 1080989263955099748) (lf 11879456911) (lf 11879456911)) (node (lf 134152566751396) (lf 16107044960) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332690051161) (lf 999877188910546958) (lf 53332690051161) (lf 53332690051161)) (lf 1148555359906676926)) (node (node (lf 14698111115) (lf 981883686490947630) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 1022431474018287628) (lf 1613893) (lf 1613893)) (node (lf 132506789404873) (lf 7231871356900223533078) (lf 132506789404873) (lf 132506789404873)) (lf 3391803)) (node (node (lf 125906229469349) (lf 139650057355318) (lf 125906229469349) (lf 125906229469349)) (node (lf 12396716465226540187664) (lf 1022425978204897318) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7449731119) (lf 7674728328156437577760) (lf 7449731119) (lf 7449731119)) (lf 3457393)))) (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 131953475846222) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569875) (lf 127558583386172) (lf 14698569875) (lf 14698569875)) (node (lf 132506789224625) (lf 96768029491236) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7379454317793767374980) (lf 9060483126) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510351) (lf 136351925076026) (lf 97318524510351) (lf 97318524510351)) (node (lf 104576584816600607743361050) (lf 999876089398919180) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2039929) (lf 14496235580) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 12081004588) (lf 14161207443) (lf 14161207443)) (node (lf 34638710399003) (lf 1144031961552699470) (lf 34638710399003) (lf 34638710399003)) (node (lf 57731139018789) (lf 6125039689778361270292) (lf 57731139018789) (lf 57731139018789)) (lf 3178773)) (node (node (lf 4228128795) (lf 837765194645454894) (lf 4228128795) (lf 4228128795)) (node (lf 1646665) (lf 1022431474555158548) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 114359276273686) (lf 909411) (lf 909411)) (lf 3440975))) (node (node (node (lf 1597579) (lf 94566926254124) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 1135032462503542884) (lf 15637749925) (lf 15637749925)) (node (lf 1098999269451923604) (lf 1022439175163199568) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 679987) (lf 999890383050047526) (lf 679987) (lf 679987))) (node (node (lf 9887652990688889487364) (lf 15301927012) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695688749) (lf 9150611983537613340730) (lf 62125695688749) (lf 62125695688749)) (node (lf 2072797) (lf 7305586271203111387150) (lf 2072797) (lf 2072797)) (node (lf 1007707) (lf 7969930296323065118788) (lf 1007707) (lf 1007707))) (node (node (lf 84023517546404981246148614) (lf 837764095133827116) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228341815) (lf 9298140915524447191126) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563847118798886) (lf 972858889278521364) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277089)) (node (node (lf 10551960982613844508686) (lf 95663954706478) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 14564270277) (lf 1022435873004388378) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 10335223834) (lf 1859787) (lf 1859787)) (lf 3342681))) (node (node (node (lf 319495) (lf 95666572099630) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 14630469686) (lf 12550758563) (lf 12550758563)) (node (lf 118211661586583) (lf 6051171644292049518604) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 999895880608186416) (lf 1728691) (lf 1728691))) (node (node (lf 1140973581) (lf 131950455947342) (lf 1140973581) (lf 1140973581)) (node (lf 16174686353) (lf 131955757547606) (lf 16174686353) (lf 16174686353)) (node (lf 6376087631) (lf 87970459942926) (lf 6376087631) (lf 6376087631)) (node (lf 2089087) (lf 8191345279398627213400) (lf 2089087) (lf 2089087))) (node (node (lf 10268893333) (lf 8855401020266358947884) (lf 10268893333) (lf 10268893333)) (node (lf 1556656) (lf 9298276032309361573990) (lf 1556656) (lf 1556656)) (node (lf 66527500754985) (lf 84672461881366) (lf 66527500754985) (lf 66527500754985)) (lf 3260721)) (node (node (lf 12013887651) (lf 9298194936729743179822) (lf 12013887651) (lf 12013887651)) (node (lf 52232104501263) (lf 16845635616) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906676909) (lf 8560036935707285307424) (lf 15906676909) (lf 15906676909)) (lf 3408231))) (node (node (node (lf 598057) (lf 1474695) (lf 598057) (lf 598057)) (node (lf 792728653582860428) (lf 1135026961187029046) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12691900403601495359512) (lf 7674539165976971395084) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523817079) (lf 936853181466918968) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940557) (lf 1135033558995271782) (lf 14026940557) (lf 14026940557)) (node (lf 134152566636692) (lf 126459138850916) (lf 134152566636692) (lf 134152566636692)) (node (lf 53332690018337) (lf 107761669537806) (lf 53332690018337) (lf 53332690018337)) (lf 3482023)) (node (node (lf 10805797005) (lf 1116991675312308270) (lf 10805797005) (lf 10805797005)) (node (lf 15369543875) (lf 1044959917515800588) (lf 15369543875) (lf 15369543875)) (node (lf 132506789388489) (lf 91269531746326) (lf 132506789388489) (lf 132506789388489)) (lf 3522875)) (node (node (lf 8412526037914533249156) (lf 981886985428484154) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 131955422724240) (lf 16845684774) (lf 131955422724240) (lf 131955422724240)) (node (lf 17114718439) (lf 108862389141536) (lf 17114718439) (lf 17114718439)) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 3473791) (lf 548883) (lf 548883)) (node (lf 3825541159) (lf 1035947773143072858) (lf 3825541159) (lf 3825541159)) (node (lf 14832787653) (lf 16845881406) (lf 14832787653) (lf 14832787653)) (node (lf 1085498367919390896) (lf 104464611000356) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812062219) (lf 136348502523958) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155279) (lf 1080966172667134010) (lf 105015240155279) (lf 105015240155279)) (node (lf 122610245066907) (lf 107761535320076) (lf 122610245066907) (lf 122610245066907)) (node (lf 13872496543863466164280) (lf 15570108476) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1243006692703223812) (lf 98967590010924) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 94905178124558541550600218) (lf 1144034160575987790) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 130307766132933) (lf 7969714097152671875092) (lf 130307766132933) (lf 130307766132933)) (lf 3293461)) (node (node (lf 6375612439) (lf 9297996778346138517550) (lf 6375612439) (lf 6375612439)) (node (lf 7047028807) (lf 1022401787874983958) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 120956346138646) (lf 811051) (lf 811051)) (lf 3244369))) (node (node (node (lf 7158066364012550996100) (lf 1080958477629521964) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 1117024661063794800) (lf 3154485291) (lf 3154485291)) (node (lf 52232775720983) (lf 1022438076188426328) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007267) (lf 11140562982) (lf 2007267) (lf 2007267))) (node (node (lf 11610988683) (lf 16643981317) (lf 11610988683) (lf 11610988683)) (node (lf 11216124826914660876304) (lf 14362001486) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 69825498701915) (lf 8559964868217642598414) (lf 69825498701915) (lf 69825498701915)) (node (lf 2056411) (lf 122058944790596) (lf 2056411) (lf 2056411))) (node (node (lf 117657945956486) (lf 119858310889516) (lf 117657945956486) (lf 117657945956486)) (node (lf 8523341883) (lf 9298276023513268551766) (lf 8523341883) (lf 8523341883)) (node (lf 128108608413863) (lf 104463537258516) (lf 128108608413863) (lf 128108608413863)) (lf 3309861)) (node (node (lf 6509830169) (lf 8043744282121173909550) (lf 6509830169) (lf 6509830169)) (node (lf 15638143177) (lf 1022408385615937568) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023323630321834) (lf 8191291202118238208026) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3473755))) (node (node (node (lf 1368199) (lf 1080959575597105159) (lf 1368199) (lf 1368199)) (node (lf 33538124898341) (lf 16107044918) (lf 33538124898341) (lf 33538124898341)) (node (lf 135804116066455) (lf 639588116927201292) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131109) (lf 11811651632) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214731789) (lf 139647037456462) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 14630518874) (lf 12550840499) (lf 12550840499)) (node (lf 8523604055) (lf 90169483231246) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544365527102) (lf 122060555403356) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14563877013) (lf 1035922479141093420) (lf 14563877013) (lf 14563877013)) (node (lf 1441952) (lf 1022401787203895308) (lf 1441952) (lf 1441952)) (node (lf 66528037642313) (lf 7674566193072293806102) (lf 66528037642313) (lf 66528037642313)) (lf 3473719)) (node (node (lf 10773348921001831055364) (lf 1474614) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644899552838074382) (lf 124805576097828) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523751535) (lf 936836688792453152) (lf 8523751535) (lf 8523751535)) (lf 3178857))) (node (node (node (lf 1253511) (lf 125356406251620) (lf 1253511) (lf 1253511)) (node (lf 1062944631225090188) (lf 1135032458745249846) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564384921) (lf 7674566187574735667212) (lf 14564384921) (lf 14564384921)) (node (lf 8523800679) (lf 999913472794427448) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 1144052852877934716) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 139653278580836) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555735073) (lf 118756785979406) (lf 53332555735073) (lf 53332555735073)) (lf 3178761)) (node (node (lf 14832328845) (lf 11677384750) (lf 14832328845) (lf 14832328845)) (node (lf 47834058006599) (lf 1022401787338113038) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803273) (lf 96767089967126) (lf 136905372803273) (lf 136905372803273)) (lf 3309885)) (node (node (lf 30239724216359) (lf 1135009372759359546) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 15235153968) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 8560262115688654241824) (lf 1974385) (lf 1974385)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 783720902088310828) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 1144034164200161370) (lf 7046766629) (lf 7046766629)) (node (lf 16443449541) (lf 1022438074980466758) (lf 16443449541) (lf 16443449541)) (node (lf 958563) (lf 122056797306916) (lf 958563) (lf 958563))) (node (node (lf 13624254603) (lf 963872583899070522) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 9150548933142830039098) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029609626) (lf 127552744914956) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1121531563521933528) (lf 7969930293024530235454) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12147925139) (lf 1144013272942362668) (lf 12147925139) (lf 12147925139)) (node (lf 1126004372998078618) (lf 1035953265466703950) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 130307497435301) (lf 91269397528596) (lf 130307497435301) (lf 130307497435301)) (lf 3227927)) (node (node (lf 4228079639) (lf 11677728814) (lf 4228079639) (lf 4228079639)) (node (lf 5973352521) (lf 1022435872735952918) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 7674566195271317061658) (lf 1941731) (lf 1941731)) (lf 3408215))) (node (node (node (lf 565253) (lf 98967724531758) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 12482723894) (lf 3959808043) (lf 3959808043)) (node (lf 103367511432038389123694614) (lf 16846094424) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023651) (lf 108862791794726) (lf 2023651) (lf 2023651))) (node (node (lf 3154255887) (lf 16912449543) (lf 3154255887) (lf 3154255887)) (node (lf 11879702673) (lf 16107044942) (lf 11879702673) (lf 11879702673)) (node (lf 6510338135) (lf 8117261024846317568014) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050675347548) (lf 122059079008326) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3825410071) (lf 131952938975276) (lf 3825410071) (lf 3825410071)) (node (lf 8523341871) (lf 1144034160576036954) (lf 8523341871) (lf 8523341871)) (node (lf 8781695141208057757862) (lf 118757188632596) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359023)) (node (node (lf 1319057) (lf 1080959575597514798) (lf 1319057) (lf 1319057)) (node (lf 14698504387) (lf 1022425977802244128) (lf 14698504387) (lf 14698504387)) (node (lf 7584194605) (lf 120956614574106) (lf 7584194605) (lf 7584194605)) (lf 3318163))) (node (node (node (lf 335879) (lf 1144009971924451374) (lf 335879) (lf 335879)) (node (lf 33538124849165) (lf 117653516173366) (lf 33538124849165) (lf 33538124849165)) (node (lf 9076770979996205891734) (lf 6493920523659648335884) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2040053) (lf 114361021104176) (lf 2040053) (lf 2040053))) (node (node (lf 5436088337) (lf 126452897726560) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 138553095848026) (lf 12550824083) (lf 12550824083)) (node (lf 14967062742) (lf 936826793187803150) (lf 14967062742) (lf 14967062742)) (lf 140203773386943)) (node (node (lf 6107389979) (lf 98967723884590) (lf 6107389979) (lf 6107389979)) (node (lf 13624729795) (lf 124803965452300) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404901) (lf 87970996813846) (lf 132506789404901) (lf 132506789404901)) (lf 3227961)) (node (node (lf 125905692565667) (lf 12080382006) (lf 125905692565667) (lf 125905692565667)) (node (lf 53331750412305) (lf 1022439172210409508) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449927759) (lf 999887084515196960) (lf 7449927759) (lf 7449927759)) (lf 3539307))) (node (node (node (lf 1253509) (lf 136351522422791) (lf 1253509) (lf 1253509)) (node (lf 25841409253391) (lf 1144050653250650166) (lf 25841409253391) (lf 25841409253391)) (node (lf 16711884953) (lf 90169349013516) (lf 16711884953) (lf 16711884953)) (node (lf 7986798647) (lf 14764703800) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 95669054717996) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 139654083887216) (lf 66524279136297) (lf 66524279136297)) (node (lf 12986944728738600452128) (lf 122055320911886) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3293449)) (node (node (lf 14832279693) (lf 95663954509870) (lf 14832279693) (lf 14832279693)) (node (lf 98531217821732469624815622) (lf 1022438071222370318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8855486620552901755048) (lf 10066821142) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195205)) (node (node (lf 88859811120682653817520134) (lf 14631207002) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1761491) (lf 124809065988152) (lf 1761491) (lf 1761491)) (node (lf 111225344864161882050265136) (lf 8560289137286418513952) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3219847))))) (node (node (node (node (node (lf 90119) (lf 3473789) (lf 90119) (lf 90119)) (node (lf 8486285992611741450374) (lf 16912908412) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430134467) (lf 124808529051708) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856721) (lf 8191102056431446442020) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1384601) (lf 1105974) (lf 1384601) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 125356808634426) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 104576584825608357357961290) (lf 96766418878476) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17114783975) (lf 13288128572) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161191059) (lf 9297942734051098345516) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289750265880) (lf 117654187327566) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1859779) (lf 8191029990041315360788) (lf 1859779) (lf 1859779)) (lf 3293453)) (node (node (lf 120957017686156) (lf 837765193437495342) (lf 120957017686156) (lf 120957017686156)) (node (lf 1035937878814244998) (lf 124804502323220) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893027) (lf 108861718052886) (lf 893027) (lf 893027)) (lf 3227975))) (node (node (node (lf 1597575) (lf 11543814188) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 1035953270701211748) (lf 11879653543) (lf 11879653543)) (node (lf 990910679371776148) (lf 16845946950) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 974899) (lf 8560081975002093977638) (lf 974899) (lf 974899))) (node (node (lf 13624369291) (lf 14630821978) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 1080966172667281466) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 191321466445914) (lf 81373390077966) (lf 191321466445914) (lf 191321466445914)) (node (lf 136905574121688) (lf 120959030493246) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1237015) (lf 1116987273641377836) (lf 1237015) (lf 1237015)) (node (lf 173731159187514) (lf 1135043453861691470) (lf 173731159187514) (lf 173731159187514)) (node (lf 1892455) (lf 8191147083631627206676) (lf 1892455) (lf 1892455)) (lf 3178785)) (node (node (lf 4228046863) (lf 139649654702126) (lf 4228046863) (lf 4228046863)) (node (lf 14564270279) (lf 124804905009178) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 90170288537626) (lf 2056431) (lf 2056431)) (lf 3227993))) (node (node (node (lf 1105927) (lf 837765197262700590) (lf 1105927) (lf 1105927)) (node (lf 11745452195) (lf 1144016568389681206) (lf 11745452195) (lf 11745452195)) (node (lf 119311441649815) (lf 16846143582) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056371) (lf 122056931524646) (lf 2056371) (lf 2056371))) (node (node (lf 95667176464518) (lf 9060483150) (lf 95667176464518) (lf 95667176464518)) (node (lf 16174686381) (lf 14362083414) (lf 16174686381) (lf 16174686381)) (node (lf 69825364451415) (lf 8117288046444081840142) (lf 69825364451415) (lf 69825364451415)) (node (lf 139105000128748) (lf 120960238452816) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 3825475609) (lf 94564443078700) (lf 3825475609) (lf 3825475609)) (node (lf 139650796044462) (lf 1135032458745249888) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500755045) (lf 7674539171474529533974) (lf 66527500755045) (lf 66527500755045)) (lf 3522863)) (node (node (lf 12013838499) (lf 9298185929530488422446) (lf 12013838499) (lf 12013838499)) (node (lf 44535523106831) (lf 1044959918857977888) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980517101) (lf 747685502832132128) (lf 16980517101) (lf 16980517101)) (lf 3424613))) (node (node (node (lf 598033) (lf 1474565) (lf 598033) (lf 598033)) (node (lf 97318390243469) (lf 117654187327542) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769431) (lf 6124994649384040972300) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007269) (lf 127555160834096) (lf 2007269) (lf 2007269))) (node (node (lf 14026940559) (lf 1117018060974129252) (lf 14026940559) (lf 14026940559)) (node (lf 134152566751380) (lf 16643981408) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332690051153) (lf 9529950222) (lf 53332690051153) (lf 53332690051153)) (lf 9408965512754617893054)) (node (node (lf 14698373275) (lf 98967724228654) (lf 14698373275) (lf 14698373275)) (node (lf 1459205866317692932) (lf 1022435872064864268) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 136904835915977) (lf 7305658333195195957270) (lf 136904835915977) (lf 136904835915977)) (lf 3440955)) (node (node (lf 125906229502117) (lf 12483723322) (lf 125906229502117) (lf 125906229502117)) (node (lf 12396716473473078722576) (lf 1022431475763118118) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194343) (lf 8560172043696106668064) (lf 16175194343) (lf 16175194343)) (lf 3482023)))) (node (node (node (node (lf 286731) (lf 3383707) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 138550545711182) (lf 1384489) (lf 1384489)) (node (lf 14832836819) (lf 1859644) (lf 14832836819) (lf 14832836819)) (node (lf 1085498367919587536) (lf 11006312484) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1138699) (lf 125353386082358) (lf 1138699) (lf 1138699)) (node (lf 105015240155303) (lf 138550948364346) (lf 105015240155303) (lf 105015240155303)) (node (lf 104576584825607806998102042) (lf 9395732492) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 66528305946681) (lf 999920069864292412) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013756563) (lf 98967589863468) (lf 12013756563) (lf 12013756563)) (node (lf 33539064422427) (lf 119853210615886) (lf 33539064422427) (lf 33539064422427)) (node (lf 107598678076773038304280644) (lf 720657307998093332) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195157)) (node (node (lf 6375612443) (lf 8412553062806469427246) (lf 6375612443) (lf 6375612443)) (node (lf 4899528773) (lf 1022435872601735188) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 8191327228716233981974) (lf 909387) (lf 909387)) (lf 3457359))) (node (node (node (lf 1335443) (lf 94567060471852) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 1080990366486626406) (lf 15637815465) (lf 15637815465)) (node (lf 1098999269854576788) (lf 1044959922079203408) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 111830139851395718072385586) (lf 1044926379994841126) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1206973497100812292) (lf 15435874309) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 62125695688745) (lf 9298239979323086733370) (lf 62125695688745) (lf 62125695688745)) (node (lf 1826911) (lf 7674521152677973508110) (lf 1826911) (lf 1826911)) (node (lf 1007675) (lf 8560226106682844512324) (lf 1007675) (lf 1007675))) (node (node (lf 83573018345606) (lf 9150422824656682041388) (lf 83573018345606) (lf 83573018345606)) (node (lf 69823216705591) (lf 9371927891819419615318) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563297027211302) (lf 9932570644) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3195173)) (node (node (lf 10551960982613844475918) (lf 1080959575597367342) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 15638012101) (lf 1044959918455324698) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 10335256602) (lf 1859755) (lf 1859755)) (lf 3359067))) (node (node (node (lf 581639) (lf 1026916381612605486) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 786486) (lf 12550758539) (lf 12550758539)) (node (lf 135804653068487) (lf 6124958620587021942796) (lf 135804653068487) (lf 135804653068487)) (node (lf 9224480056518695862450) (lf 1044931877552980016) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731791) (lf 136347495546887) (lf 2214731791) (lf 2214731791)) (node (lf 8855234388183685070992) (lf 136353804124246) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8523604059) (lf 6125057700878335901710) (lf 8523604059) (lf 8523604059)) (node (lf 14093884496544902529118) (lf 120960775323736) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805780631) (lf 981879283209945132) (lf 10805780631) (lf 10805780631)) (node (lf 1556640) (lf 124805308178464) (lf 1556640) (lf 1556640)) (node (lf 66528037642341) (lf 720658407509721110) (lf 66528037642341) (lf 66528037642341)) (lf 3309873)) (node (node (lf 8338730055520019054755) (lf 9298239972726016966702) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100949364644900102929465414) (lf 1022408385884373028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484269) (lf 91270202834976) (lf 16980484269) (lf 16980484269)) (lf 3424615))) (node (node (node (lf 79791760605869320014184452) (lf 12080685134) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062946280693907620) (lf 1144034160575987766) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12691900407449987383320) (lf 84671790792716) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8121147495) (lf 12751192120) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 1135039056553410672) (lf 11879587985) (lf 11879587985)) (node (lf 31339772796967) (lf 131956697071716) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332689952801) (lf 108861181181966) (lf 53332689952801) (lf 53332689952801)) (lf 3514795)) (node (node (lf 14832378011) (lf 1135006073821823022) (lf 14832378011) (lf 14832378011)) (node (lf 15369576645) (lf 15234859020) (lf 15369576645) (lf 15369576645)) (node (lf 132506789388457) (lf 7674638250666331865110) (lf 132506789388457) (lf 132506789388457)) (lf 3195197)) (node (node (lf 8412526040113556504708) (lf 102266661765178) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16107839632) (lf 124806381404208) (lf 16107839632) (lf 16107839632)) (node (lf 16040911023) (lf 7969930276531855818784) (lf 16040911023) (lf 16040911023)) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 3506559) (lf 548899) (lf 548899)) (node (lf 7046766631) (lf 1080983769416859738) (lf 7046766631) (lf 7046766631)) (node (lf 14832787605) (lf 15235317828) (lf 14832787605) (lf 14832787605)) (node (lf 1085498367650955440) (lf 108862657576996) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 9597722763) (lf 138547525812278) (lf 9597722763) (lf 9597722763)) (node (lf 131404458762415) (lf 1116994970222968890) (lf 131404458762415) (lf 131404458762415)) (node (lf 122610245001371) (lf 114358605185036) (lf 122610245001371) (lf 122610245001371)) (node (lf 13872496543863466033208) (lf 107764890763326) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 151734215417860) (lf 1035926881885274156) (lf 151734215417860) (lf 151734215417860)) (node (lf 94905178115550791936065562) (lf 131948912312398) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 130307766132901) (lf 87970862596116) (lf 130307766132901) (lf 130307766132901)) (lf 3326229)) (node (node (lf 4228128783) (lf 9371783754641110941742) (lf 4228128783) (lf 4228128783)) (node (lf 5436416069) (lf 1022405086409916438) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 8560289131788860375062) (lf 614443) (lf 614443)) (lf 3260753))) (node (node (node (lf 106501) (lf 1116987274648551468) (lf 106501) (lf 106501)) (node (lf 3020251171) (lf 1135039059573309552) (lf 3020251171) (lf 3020251171)) (node (lf 48934106488855) (lf 1022439175700070488) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 7231979452087373643814) (lf 2007251) (lf 2007251))) (node (node (lf 11611021453) (lf 16644104312) (lf 11611021453) (lf 11611021453)) (node (lf 11879702701) (lf 14630469710) (lf 11879702701) (lf 11879702701)) (node (lf 6510338139) (lf 82472901722126) (lf 6510338139) (lf 6510338139)) (node (lf 2056379) (lf 127556503011396) (lf 2056379) (lf 2056379))) (node (node (lf 117657878806662) (lf 11543511084) (lf 117657878806662) (lf 117657878806662)) (node (lf 4228309039) (lf 1026940568519573594) (lf 4228309039) (lf 4228309039)) (node (lf 135805189808295) (lf 107762072190996) (lf 135805189808295) (lf 135805189808295)) (lf 3162407)) (node (node (lf 6509830161) (lf 8855401021365870575662) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 1022413883174158368) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 114359544709146) (lf 1941613) (lf 1941613)) (lf 3490139))) (node (node (node (lf 1630343) (lf 1080959577141149742) (lf 1630343) (lf 1630343)) (node (lf 33538393350181) (lf 16643981366) (lf 33538393350181) (lf 33538393350181)) (node (lf 9076798002144061571270) (lf 7674485122781442850828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566565) (lf 104465416306736) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288473613) (lf 1135024762902249558) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 125358956118106) (lf 12148170915) (lf 12148170915)) (node (lf 8523604047) (lf 91268994875406) (lf 8523604047) (lf 8523604047)) (node (lf 115457101795695841518534718) (lf 127558247841886) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14563942553) (lf 1080958476085887020) (lf 14563942553) (lf 14563942553)) (node (lf 4765294659) (lf 1022407284762116108) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642281) (lf 8117288050842128351254) (lf 66528037642281) (lf 66528037642281)) (lf 3522871)) (node (node (lf 10773348923201055662084) (lf 12080234550) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1712209) (lf 1022425978070679588) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 972865486348288032) (lf 7584211023) (lf 7584211023)) (lf 3228009))) (node (node (node (lf 1384583) (lf 125356405981191) (lf 1384583) (lf 1384583)) (node (lf 1062946280693858444) (lf 1135033558256894006) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 136903762043081) (lf 87970325725196) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800663) (lf 13959299128) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 810743601981407276) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 131956831289446) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287299617) (lf 8191345238716696985614) (lf 53332287299617) (lf 53332287299617)) (lf 3211529)) (node (node (lf 10805747853) (lf 95662746550318) (lf 10805747853) (lf 10805747853)) (node (lf 56630687948871) (lf 1022405085873045518) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803241) (lf 936831191234314262) (lf 136905372803241) (lf 136905372803241)) (lf 3350935)) (node (node (lf 56628540203047) (lf 1144016572014116922) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107619411) (lf 16845766704) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 118757993938976) (lf 62129454063665) (lf 62129454063665)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 783720902222528556) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 126455917625440) (lf 3825606697) (lf 3825606697)) (node (lf 14564237461) (lf 1022439174492110918) (lf 14564237461) (lf 14564237461)) (node (lf 958547) (lf 127554355527716) (lf 958547) (lf 958547))) (node (node (lf 10403045515) (lf 1080966174210916410) (lf 10403045515) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 9298122885732774887482) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9224362949183415074970) (lf 5534689832924518449166) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136905708437736) (lf 8191291221909447508030) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12147957909) (lf 11543167020) (lf 12147957909) (lf 12147957909)) (node (lf 1126004372998013082) (lf 1080990361923141710) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9003074085041039229124) (lf 7305703368091958116372) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408159)) (node (node (lf 6375563287) (lf 125356003328046) (lf 6375563287) (lf 6375563287)) (node (lf 7047094345) (lf 1044959918186889238) (lf 7047094345) (lf 7047094345)) (node (lf 2056429) (lf 8117288053041151606810) (lf 2056429) (lf 2056429)) (lf 3424599))) (node (node (node (lf 1155205) (lf 98967723819015) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 981886979388424246) (lf 11745468587) (lf 11745468587)) (node (lf 122610110882003) (lf 15235514460) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023635) (lf 8191291208715307974694) (lf 2023635) (lf 2023635))) (node (node (lf 5301985295) (lf 16912539772) (lf 5301985295) (lf 5301985295)) (node (lf 16174686383) (lf 16643981390) (lf 16174686383) (lf 16174686383)) (node (lf 69825498701903) (lf 84671925010446) (lf 69825498701903) (lf 69825498701903)) (node (lf 14020088513050675347516) (lf 127556637229126) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972893719) (lf 136350985551916) (lf 5972893719) (lf 5972893719)) (node (lf 12819325103) (lf 9298185953719744233562) (lf 12819325103) (lf 12819325103)) (node (lf 9076843046387410583718) (lf 120956211920916) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408175)) (node (node (lf 1335331) (lf 1135002771931267118) (lf 1335331) (lf 1335331)) (node (lf 14698504331) (lf 1022431475360464928) (lf 14698504331) (lf 14698504331)) (node (lf 8389501029) (lf 8560289133987883630618) (lf 8389501029) (lf 8389501029)) (lf 3375457))) (node (node (node (lf 598023) (lf 12080685110) (lf 598023) (lf 598023)) (node (lf 59927477723173) (lf 6443089974) (lf 59927477723173) (lf 59927477723173)) (node (lf 9076798002144061472918) (lf 7231790286609372577804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712114357) (lf 118759067680816) (lf 16712114357) (lf 16712114357))) (node (node (lf 5436219409) (lf 138546787385349) (lf 5436219409) (lf 5436219409)) (node (lf 837768498751226002) (lf 139652607492186) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 139652943790294) (lf 999877188910514190) (lf 139652943790294) (lf 139652943790294)) (lf 1148555360443678942)) (node (node (lf 12550627475) (lf 837768498414829614) (lf 12550627475) (lf 12550627475)) (node (lf 14161600707) (lf 124803965485068) (lf 14161600707) (lf 14161600707)) (node (lf 136904835916005) (lf 6125057705276382412822) (lf 136904835916005) (lf 136904835916005)) (lf 3277113)) (node (node (lf 125906229436579) (lf 126455917625398) (lf 125906229436579) (lf 125906229436579)) (node (lf 62128917192777) (lf 1044959919126413348) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449927727) (lf 10737909792) (lf 7449927727) (lf 7449927727)) (lf 3285391))) (node (node (node (lf 1384581) (lf 136351522545784) (lf 1384581) (lf 1384581)) (node (lf 34637770711055) (lf 12482887738) (lf 34637770711055) (lf 34637770711055)) (node (lf 1117012018962432152) (lf 7010510422517748121612) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7986667575) (lf 14898937912) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 7895990184446622285868) (lf 1812127763) (lf 1812127763)) (node (lf 66524279136281) (lf 138555109113976) (lf 66524279136281) (lf 66524279136281)) (node (lf 827491) (lf 127552879132686) (lf 827491) (lf 827491)) (lf 3326217)) (node (node (lf 87971266199692) (lf 1026916379263418414) (lf 87971266199692) (lf 87971266199692)) (node (lf 118210990497987) (lf 1044959917650018318) (lf 118210990497987) (lf 118210990497987)) (node (lf 9150634525732254580904) (lf 7674701301061115166742) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3227973)) (node (node (lf 88859811120685952419553286) (lf 1474656) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1794259) (lf 127558583386168) (lf 1794259) (lf 1794259)) (node (lf 13577312605488510795824) (lf 122056528871456) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3375485))))) (node (node (node (node (node (lf 155655) (lf 3506557) (lf 155655) (lf 155655)) (node (lf 1035920284480454790) (lf 17047126142) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14430134419) (lf 124809065988156) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 91270471270436) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1646745) (lf 9060335670) (lf 1646745) (lf 1646745)) (node (lf 97318524510375) (lf 126456320278586) (lf 97318524510375) (lf 97318524510375)) (node (lf 104576584825608357357961242) (lf 936825693676175372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114783959) (lf 999913472794427452) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403111059) (lf 98967589666860) (lf 10403111059) (lf 10403111059)) (node (lf 1405189058262794264) (lf 1080981565829988430) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1859747) (lf 82473304375316) (lf 1859747) (lf 1859747)) (lf 3326221)) (node (node (lf 2214813719) (lf 7896044228741662457902) (lf 2214813719) (lf 2214813719)) (node (lf 8486466154191170060422) (lf 124804502355988) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 7969930271034297679894) (lf 893003) (lf 893003)) (lf 3260743))) (node (node (node (lf 1204363) (lf 11543830572) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 1080989266974998628) (lf 15637749927) (lf 15637749927)) (node (lf 1098999269854691476) (lf 1022435876628267088) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 811091) (lf 96768163708966) (lf 811091) (lf 811091))) (node (node (lf 7453250302387237781643) (lf 14630838362) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1135009369001033786) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810651) (lf 5903633721598635327502) (lf 1810651) (lf 1810651)) (node (lf 1024123) (lf 122058542137406) (lf 1024123) (lf 1024123))) (node (node (lf 5838675991) (lf 102266124582956) (lf 5838675991) (lf 5838675991)) (node (lf 1564735) (lf 981902372954128470) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 96766955749396) (lf 57731273252903) (lf 57731273252903)) (lf 3211553)) (node (node (lf 6375530511) (lf 963865983540903982) (lf 6375530511) (lf 6375530511)) (node (lf 15638012103) (lf 1022425977399590938) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 91269800181786) (lf 1958091) (lf 1958091)) (lf 3277145))) (node (node (node (lf 122887) (lf 11678048302) (lf 122887) (lf 122887)) (node (lf 12550791339) (lf 639030) (lf 12550791339) (lf 12550791339)) (node (lf 135804250415255) (lf 15571116136) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859795) (lf 127554489745446) (lf 1859795) (lf 1859795))) (node (node (lf 95667109314694) (lf 125353386082382) (lf 95667109314694) (lf 95667109314694)) (node (lf 132503030833297) (lf 125358687682646) (lf 132503030833297) (lf 132503030833297)) (node (lf 6376087639) (lf 8191075022739054264334) (lf 6376087639) (lf 6376087639)) (node (lf 139105000128732) (lf 122059750096976) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 5972959257) (lf 1080958476085739564) (lf 5972959257) (lf 5972959257)) (node (lf 12819243169) (lf 1080990361923141728) (lf 12819243169) (lf 12819243169)) (node (lf 57731273498665) (lf 8117261029244364079126) (lf 57731273498665) (lf 57731273498665)) (lf 3211569)) (node (node (lf 11476983971) (lf 8855473078959908634670) (lf 11476983971) (lf 11476983971)) (node (lf 52232238784527) (lf 10738229280) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175177901) (lf 7231871362397781671968) (lf 16175177901) (lf 16175177901)) (lf 3457381))) (node (node (node (lf 335897) (lf 1474693) (lf 335897) (lf 335897)) (node (lf 130304007577765) (lf 119853210615862) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526963769417) (lf 8191029985643268849676) (lf 66526963769417) (lf 66526963769417)) (node (lf 16443547829) (lf 127550328635448) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805715085) (lf 1080990363466727526) (lf 10805715085) (lf 10805715085)) (node (lf 1098977826827436180) (lf 16912449632) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332690051105) (lf 7674701296663068655630) (lf 53332690051105) (lf 53332690051105)) (lf 3162371)) (node (node (lf 981886983751221386) (lf 1035926882019491886) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11953940559313576148996) (lf 1022438071088152588) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835915945) (lf 7674593214670058078230) (lf 136904835915945) (lf 136904835915945)) (lf 3473723)) (node (node (lf 6641602578041397330052) (lf 102266661617722) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16107839688) (lf 1044959919260631078) (lf 16107839688) (lf 16107839688)) (node (lf 17114734831) (lf 107762877497376) (lf 17114734831) (lf 17114734831)) (lf 3539313)))) (node (node (node (node (lf 548875) (lf 3408255) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 139650057355342) (lf 2751782949) (lf 2751782949)) (node (lf 14564352197) (lf 2056252) (lf 14564352197) (lf 14564352197)) (node (lf 1085498367919587504) (lf 999889283538452516) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1006739467) (lf 126452897726518) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 139650460008506) (lf 97318524477583) (lf 97318524477583)) (node (lf 122610379350219) (lf 7674701295563557027852) (lf 122610379350219) (lf 122610379350219)) (node (lf 66527500640313) (lf 14764703804) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161240211) (lf 963869287847215148) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 1080983764853276750) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 107598678076773038304280612) (lf 7231844334202947633172) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227925)) (node (node (lf 2214780943) (lf 8855274920576303972398) (lf 2214780943) (lf 2214780943)) (node (lf 5436416071) (lf 1044959918052671508) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 118757322850326) (lf 909355) (lf 909355)) (lf 3490127))) (node (node (node (lf 1597587) (lf 1035922481221517356) (lf 1597587) (lf 1597587)) (node (lf 1044931881915957412) (lf 1117019163505655910) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1761367) (lf 13959454800) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 11140530214) (lf 2023669) (lf 2023669))) (node (node (lf 1206988890263601156) (lf 15436144742) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11215841098488869093392) (lf 9372026955618059157562) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332690034775) (lf 8117243010447808053262) (lf 53332690034775) (lf 53332690034775)) (node (lf 2072827) (lf 114362363281476) (lf 2072827) (lf 2072827))) (node (node (lf 963853893275631750) (lf 11543363628) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228341807) (lf 1080981565830070358) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777095) (lf 9932603412) (lf 131407277777095) (lf 131407277777095)) (lf 3227941)) (node (node (lf 10551960982613441822734) (lf 1116988373153202222) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 14564335817) (lf 16845586458) (lf 14564335817) (lf 14564335817)) (node (lf 2056395) (lf 7674701303260138422298) (lf 2056395) (lf 2056395)) (lf 3391835))) (node (node (node (lf 1171591) (lf 1035923580867362862) (lf 1171591) (lf 1171591)) (node (lf 6862972516324592599178) (lf 15301640246) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 122609976533143) (lf 6493893502061884063756) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 11811618864) (lf 2007157) (lf 2007157))) (node (node (lf 3288473615) (lf 136348502523982) (lf 3288473615) (lf 3288473615)) (node (lf 1466419) (lf 138552827412566) (lf 1466419) (lf 1466419)) (node (lf 69825364418639) (lf 6493992582353198022670) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544902529086) (lf 122060286967896) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14563877015) (lf 8855419034664868462636) (lf 14563877015) (lf 14563877015)) (node (lf 12752126112) (lf 1022395190134030348) (lf 12752126112) (lf 12752126112)) (node (lf 66527500738633) (lf 720658407778156566) (lf 66527500738633) (lf 66527500738633)) (lf 3408183)) (node (node (lf 1351717) (lf 9298276001523035996206) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929465358) (lf 1022413883442593828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 96767761055776) (lf 1957999) (lf 1957999)) (lf 3457383))) (node (node (node (lf 1106053) (lf 119858847760389) (lf 1106053) (lf 1106053)) (node (lf 8707655931444491223180) (lf 138546787385398) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564384969) (lf 6125039685380314759180) (lf 14564384969) (lf 14564384969)) (node (lf 8121147479) (lf 13153894456) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027071633) (lf 1135043454599921784) (lf 14027071633) (lf 14027071633)) (node (lf 34638441930791) (lf 136354743648356) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332555800657) (lf 8191291195521168441358) (lf 53332555800657) (lf 53332555800657)) (lf 3547567)) (node (node (lf 10403094669) (lf 1144013273076580398) (lf 10403094669) (lf 10403094669)) (node (lf 1026930679425286276) (lf 16845471756) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 7969786155846221561878) (lf 136904835899593) (lf 136904835899593)) (lf 3244349)) (node (node (lf 8412526040113757855876) (lf 1080966177230815290) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 131955422724240) (lf 1022431476434206768) (lf 131955422724240) (lf 131955422724240)) (node (lf 17114718383) (lf 8560226086891635212320) (lf 17114718383) (lf 17114718383)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 1117012566435889242) (lf 3288670245) (lf 3288670245)) (node (lf 14832836805) (lf 1022431477910601798) (lf 14832836805) (lf 14832836805)) (node (lf 1085497268139327664) (lf 114360215797796) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10403029131) (lf 12483354682) (lf 10403029131) (lf 10403029131)) (node (lf 131403519221903) (lf 1135009369000886330) (lf 131403519221903) (lf 131403519221903)) (node (lf 9224371956933029675210) (lf 8191345237617185357836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775456473) (lf 8560181067388035842110) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12147925139) (lf 1080962878159061036) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124557991190806554) (lf 138546787385422) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 134705812644005) (lf 90169885884436) (lf 134705812644005) (lf 134705812644005)) (lf 3162391)) (node (node (lf 6375612431) (lf 117659421818926) (lf 6375612431) (lf 6375612431)) (node (lf 5973286981) (lf 124804636540950) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 122055857782806) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3342673))) (node (node (node (lf 172037) (lf 1144008872278605868) (lf 172037) (lf 172037)) (node (lf 3959791659) (lf 1135043457619820664) (lf 3959791659) (lf 3959791659)) (node (lf 103367511432038939215151174) (lf 1044959922616074328) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007219) (lf 7674701309857208188966) (lf 2007219) (lf 2007219))) (node (node (lf 774698310208405636) (lf 16912449541) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030849709) (lf 786510) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332690001999) (lf 5903651735997144842254) (lf 53332690001999) (lf 53332690001999)) (node (lf 2072701) (lf 114362497499206) (lf 2072701) (lf 2072701))) (node (node (lf 1677910037) (lf 125355869110316) (lf 1677910037) (lf 1677910037)) (node (lf 69823216672815) (lf 1080983764853325914) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870068535266394310) (lf 108861583835156) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309863)) (node (node (lf 1297089471455625232) (lf 8855419035764380090414) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 6107553867) (lf 124805307662368) (lf 6107553867) (lf 6107553867)) (node (lf 7584194661) (lf 118757591285786) (lf 7584194661) (lf 7584194661)) (lf 3539291))) (node (node (node (lf 139271) (lf 1116988374160179246) (lf 139271) (lf 139271)) (node (lf 26941055082509) (lf 16912449590) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191327264458147414166) (lf 78074720927756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980582645) (lf 107763951239216) (lf 16980582645) (lf 16980582645))) (node (node (lf 5435957261) (lf 125353251864672) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 131956025983066) (lf 12148170899) (lf 12148170899)) (node (lf 140202699612375) (lf 792711603769704462) (lf 140202699612375) (lf 140202699612375)) (lf 140204310388927)) (node (node (lf 972865490711134356) (lf 1135001672419639340) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 13356277955) (lf 1022408384273760268) (lf 13356277955) (lf 13356277955)) (node (lf 108807456308923179341512744) (lf 8191075027137100775446) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178809)) (node (node (lf 99517145063587) (lf 117659824472118) (lf 99517145063587) (lf 99517145063587)) (node (lf 53331750412361) (lf 1022431475628900388) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584210991) (lf 1044923081459957792) (lf 7584210991) (lf 7584210991)) (lf 3391851))) (node (node (node (lf 1646727) (lf 126455917879398) (lf 1646727) (lf 1646727)) (node (lf 1433647) (lf 1135039055815114806) (lf 1433647) (lf 1433647)) (node (lf 136903762043033) (lf 6125057699778824273932) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523800631) (lf 14496235576) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 783720896786710572) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 136355548954736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12986944728738600517712) (lf 120955809267726) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227913)) (node (node (lf 14832378005) (lf 963865983540707374) (lf 14832378005) (lf 14832378005)) (node (lf 98530627489893313900199942) (lf 1022413881966198798) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052579048063176) (lf 10066788374) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3547567)) (node (node (lf 88858040197222780681601030) (lf 1474638) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107586627) (lf 124807857881144) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488510992464) (lf 8191345248612301635616) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 98967590314028) (lf 1138823) (lf 1138823)) (node (lf 7046832169) (lf 131953475846240) (lf 7046832169) (lf 7046832169)) (node (lf 16443449493) (lf 1044959921408114758) (lf 16443449493) (lf 16443449493)) (node (lf 958515) (lf 792724797640802342) (lf 958515) (lf 958515))) (node (node (lf 11476787339) (lf 1116994971229945914) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 981886979791339578) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9224371956382669815962) (lf 6493920524759159963662) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905708437720) (lf 114361960628286) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1253525) (lf 94563234922540) (lf 1253525) (lf 1253525)) (node (lf 1126002723126591642) (lf 1117019159478976590) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9003074085041039229092) (lf 7674638249566820237332) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440927)) (node (node (lf 4228079631) (lf 131953073193006) (lf 4228079631) (lf 4228079631)) (node (lf 7047159881) (lf 16845553686) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 8191075029336124031002) (lf 1941707) (lf 1941707)) (lf 3490135))) (node (node (node (lf 1220741) (lf 98967724548142) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 102261024309302) (lf 11611234467) (lf 11611234467)) (node (lf 122610110881991) (lf 16846127196) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 114360350015526) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723237347941498886) (lf 17046757502) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879686313) (lf 16912449614) (lf 11879686313) (lf 11879686313)) (node (lf 6510338127) (lf 6125039686479826386958) (lf 6510338127) (lf 6510338127)) (node (lf 14020088513050138345532) (lf 8191327260602071187536) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2214797333) (lf 138550008840236) (lf 2214797333) (lf 2214797333)) (node (lf 17114325179) (lf 9298194960918998990938) (lf 17114325179) (lf 17114325179)) (node (lf 9076870067985174806694) (lf 122055723565076) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440943)) (node (node (lf 2617548835) (lf 8486529190285791756334) (lf 2617548835) (lf 2617548835)) (node (lf 119860392116362) (lf 1022435873407041568) (lf 119860392116362) (lf 119860392116362)) (node (lf 7315693613) (lf 122056126218266) (lf 7315693613) (lf 7315693613)) (lf 3408225))) (node (node (node (lf 335877) (lf 12080701494) (lf 335877) (lf 335877)) (node (lf 90673421238059478307651620) (lf 125351037091894) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9076798001593970114710) (lf 7674512144379207122956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 8191345257408394657840) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956877) (lf 1035953267547095140) (lf 9731956877) (lf 9731956877)) (node (lf 99517816152213) (lf 15301640288) (lf 99517816152213) (lf 99517816152213)) (node (lf 17047478490) (lf 9529917454) (lf 17047478490) (lf 17047478490)) (lf 1148555360443678910)) (node (node (lf 14698111123) (lf 12081020974) (lf 14698111123) (lf 14698111123)) (node (lf 14161633475) (lf 1022421578413490188) (lf 14161633475) (lf 14161633475)) (node (lf 128108608659657) (lf 90170020102166) (lf 128108608659657) (lf 128108608659657)) (lf 3309881)) (node (node (lf 99517413531813) (lf 136351522422838) (lf 99517413531813) (lf 99517413531813)) (node (lf 62128917192721) (lf 15235055652) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523735119) (lf 7674701306558673305632) (lf 8523735119) (lf 8523735119)) (lf 3375473))) (node (node (node (lf 1253521) (lf 138550545711111) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169894) (lf 117660227125306) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1794139) (lf 7231871351402665394188) (lf 1794139) (lf 1794139)) (node (lf 17114800375) (lf 15570108472) (lf 17114800375) (lf 17114800375))) (node (node (lf 10134659219) (lf 8043564137036567134252) (lf 10134659219) (lf 10134659219)) (node (lf 1405154423445192728) (lf 139654620758136) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 843875) (lf 5903633724897170210836) (lf 843875) (lf 843875)) (lf 3195149)) (node (node (lf 120957017735316) (lf 1116988373153005614) (lf 120957017735316) (lf 120957017735316)) (node (lf 127008023060679) (lf 15234875406) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579047833768) (lf 104463671476246) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3260741)) (node (node (lf 96218610196643) (lf 15302295652) (lf 96218610196643) (lf 96218610196643)) (node (lf 1728707) (lf 1859640) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 127554087092256) (lf 132507192074449) (lf 132507192074449)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p25766 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x121a367c6bd1e7e1b3a3c6c7e50f193f3e26286cc9f9b12440b34fcb85ba19327e4c2c504e93f1e01f804105c13f1601e8041056e08f41374fc38b52184a7e0cf3d0ecd1fb63fb83f30fd93c26784862c9e9b177433d81f51e9a0a0a39dc80d0e753efe1078be69f6f3edc0364fbd8bce1b7a7ddc5e50a713e7e2f482bd0c1d147628086590ad214723e3c7e50f8d3bf62ec85288def1fbc37b806c900301b47cf81d08f8b1f143fb88028e2f1fe438b47eb90021fac3164b2789463bf2410cb9f05e62faa31cc321104118c631c8631164e1a7a37cc6f900d93ee63d1870d8ff61c327dbc6ff0de91e963d287ef1f6b1ca40db4b2788e21acc3588b269f670bcc4204fb1894622a2593c4d9188a1ac45938faf9f5e12bc25884b316153ebe7d78b1909862cc27d7c4c509922c12593c6b30d623ebc59d84cf961a133c5934faf8d661ac45818b2d965a12dc5894b03897212f458147518fee1d427d6c7f70fdb1fb43164fab8fde1e92384c7f90e113ea67a387668dff1fec37f4fa782aa03b40454fa58642207a7d1c5690d393e86077808a91b32ebc0c38b9e91af235c46c808a9f3f1cb437a46f98df2044c3ee87109e6301b479887a68f271e943f787928e5f1fbc3974351857a0d427cec2cb0592022a216c2b70bd20a8a10bc21703a11096212863508591dae35582d102b63be4243876b0eee1eda7cdc6b10d0a17ac36f4f998d5a0cb43e04f5d8cfa3d727bccf790dbd1e763fb879c8f1f1f0c3c74f9781e2022a7cac7770ed53e4e15a829e9f230ad41514f478fca1f3a405c6ad065a3d1a3b0c6ad05a20cac18746cf90161d8435486cf0c4a0c3a7c7cf070ff93e361fa84af09093e2e356815b096a12227c4c8010f7d3e1e0b2831c9f0b19cc2ec86cc9f0716ac323849c9ebb04a417c46238f5e188a76dc0e301851b162e286c49db30eb4045431f8d6a3b6418f8edb05b20b6c7ae4f819e6201b276cc6b50b62092c1268ed89eff1ca43adc7ef0eb53df6115857e8f531ea43afc7bb0ebd3dee1fa84388de3174c3784f798c7e0c627bbc5e90c251f663ec85969eeb179c36e4f738d0e1b727adc6b50c960b6416d8f5b093d1ba637487fe863b1ad4123833d06393dc612385b28de31aac3d786f10c451eb631b864b084d1bc63d686cd0de218643fe86ba9edf20343d646238d561224243858d0c451b4e35486d28d8f198425586c69edb177c36947c18cee1b423d7c6a71016203c37886e90ffa1ebc7b646ed8dda1f02799c06d1e660c1a7b6c489090e161c30e86ba9ed7041c09a4f698d6a0c7222ec3ff080200ca22bc45d0c7a115a7b3c5e10d5219dc19b86ce9ecb1aa433985d90d9d3d8e281850704091ed637687b49ec31ad418f4efd89921aa41f686bb0ffa1bc43d6880b1df90fb626483b70bbe1aa430c861d0d9a0fb42424f5f90021eba7aec3bd1eb70eec01943ed87da1eba7acc7cd1021188e31186cc9eaf141428380329eab0f6474f4f538cea133c3664f518bf21f863ff88010fc13d3e76f87de8f971cec40687de8ec7174c3a2c6a90d9d1bae0e4820a8a5b3cfc40543c989fe1d8c3b386e90dd61cf43e587d9050a14b41e485968ddf1bbc3a24f4d8a563d2e39f87cd8fee1f327a4c23b04fd16962d485a506311f5e3eb85968dab1b5479d827e9e8f0b441874f4584760b4418b4f43829e04b2366c6a90d993d063d68f3f901a1ff279ec7e50e813cee3a087e5102504be06380c5004e01fc0974f39840617b41034f3780a6080c2f68f189e6b0c140368f338eba3cc63ee86f88a630d5c1c2429180a614c414882049e5f010c04d80b685d7010411181c103d50b86170863705d53cb60298225051a080a082c4030931040e08281030c99017e031805f012202aa6f9c2d3063137be31f864b08a910f621e84410c9937b66f78df3073a37b26f7c39f073637ba795c1c103d13ca602a8f2886270c841894f279e4e16cc35981669bcb0894111826c9bc7378c6f283951bdd3ca61ad83829bc70e741cc8de29e4f1ad412085b29e47014c7914001801a000410c81d09e4b12542d94f23840e00c41c34f2187460fba78fc055074e022a78ecdff0bea37c278dc5030d621a14326472d8ff61cb278cc22300a607041034f17851a3c56029822504111e0e3fc87829e271ac433f865e9e230c5c0d7876310021c72787c6a70ec21da437886ed0ffa1ed424384890c3a161c360465f8bde0d0436f41ab865e02f40d545c98d5e172432f86c49e1b1aa433b83390da93c2e1d8808a9e131fb43fb87649e0f20343b04f058d520b4433b83171dea1b3a1f6c6e9101d0f9e1f3808307d93b5e76b849e9dd31ad47744f0385a60ba2780c5010a393bfe091817e9dfb1aa42ef83b70d9a188c2424efb8d5e12a43634ef982b60c5a77bc12903513bc635786c686271aa477886f10ffa0c4c3b186e9101e1b4436986190b061af2189c3110c3e0c4a77ac80f1de720043b14ef18d521d8440583110c4a1b42777c6af0d890c4e18985890d793bb635a83189dd71aa43d687af0de21ba43fe880f0d76160c3664ee984820c72773c15b0476121c31583169dcb1aa42f082330d9e165c40787d790021f5a771c2d9040d3b86355815b06253b7e406880a9dbb048c1724edb893a192c18f4ed9893a3b5e204840b006515e611d8237120515de2bb80890af1) (q (ReplayFast.packedGroup 6 0x332c0c88cb49ed708b42bd4f63876e12127a9c2c3057e022a7a6c02f02593d16083812c85671bec3a682b2880f115c22a840702593cfe32c857a9e2311943484f0584760c5a3c5c22d0afd10de3c5879d086d3bf607180c49df308cc3dd4ee79c82149c75c4ed79cfa1a3c7674ccd86ae0e1a626c5450d211b5635486d4906f1ab4788480d865e3b9a3fdc23719991fe60278c4c8ed70cac3b547f78d663b5a3fac4ff1e991fbe3588f788fd31ab477c47e5865a3c123f1c4ff106d0c6635983188fbb13fc77e47db8d523cfa3ecc6ab1f19085e01c8216825f014409747d586523d123e0c6a90f811f261d783e88a1b13f4286452989fe14a20e9c03903a5074601c81d086cb00ec1b2436780760d9a057c035015d02ae01a80aa815b00d405640b1806a02c2095c049025502fe02380be83f3012c0fc41fb809607ea0fbc04b03ed045601b811486d300ec1b441d5807207520fec04b03f9044e01b811286f301341bc437b809a0dea1bbc04d06ed1b4635486d08a5713fc295462d901a18b23e1c80d0f911e6640687988eff1f743bf47318fba1cc2381c7dd0e051d2e3ee874a8f2b1f743ca47878fba1e1a3c2c7ef0fa91df63f7877c8e371fbc38d470f8fde1c3a3bbc7ef0f091d563bb87548e731ddc39c47238eee1c8a3cfc7c30f3d1c863e187208f771f943ec47ab8fca1f8a3c0c7f70fe91dd63ba87808f2f1dd43d547898eea1e5a3bdc7750f111dce3dd87728e9b1eec3a647378f761cda399c7bb0e651db63fd877a8e6b1fec3b640178ff2005a37ec7f90e6918b63f4862c8b2f1f6c2cb406d8dfa01b237dc6fb00d91bd637a806c8de71bcc0364f438d523db2187c6ad061d0c5e356831686231ab418843158d5a0c5235dc6a70d751b0635386c08d7f1a9c35f44898d561222246c6ab091912163558484890f1aac243448b8d56122a287c4fd0a1d144627e8510903f015440f47ff809e1ffa28ec5050a393ce60288f429e6f1ac47de4edb809e3b6a362c5031f7510b611e842c8d5f1abc3624f2b8d623dd2781c6b11ee51bae02986ea852308941484ee384463cda71ac0531e711b1e35786c68a6301542984e3180a23daa701c5df1ea5041635981049be71ad46f94e0184463caa32fc6b10cbd080e0298202840b014c102420780a6081a105c05304150e1e02a8386870b01541c2438380aa0e0a1c4c05507111b8635886e08dbf1ac436f46e38d621b8a36ec6b10db91b9635886e48413014c10441e9808207a224dc6b3093512663598498893f1acc24f44978d66125a24ec6b30939073628381cc86c314141b040c7809e031a29fc5030a7d04c60288130826b014409a413380a204ca062c04f0189030602780c08187013c06140b7807a02da096c0510259147e280851e8a431404290453d8a0614f229dc5030a7514e628185388a6f140c29b41e78082079a0f7c04103dd07ae02081ea83db01040f6436f80860dba18dc6b50635148e28085228d931abc36446c38d5e1b0a417c04f105d1d06353874080fb010403e4d9d8d663e0a6aec0531ec53336190815b1e1e3b8263fc25904aa31ea63ec3751d791b9e2328cf2802f1b9c00b4c779f820a12626c0c1013e028605085b29103369c6e6818919a921de67e81891b8121ce2328d8e90db399472e868f1c9d0446326811110b921866ee8e8909ea3a2a42ec5ad0b56029c7ab483b830a05fc04b80b6906f1764295482f81ca1ffa40fc35b0709206e319863b0d351ffe05080c28f9f013c02982a08e831aac3568aa28d9f15a434d46bd8cb611ec34f46a58d06196c238869e8d4712f42598b108c631a8c31786a48a3b0e941d583608633196c1fe864c80fb01d401181ea80df36746aa819919890076318807d008201bc01f88b9003a3e7c2b083190a3a0b84367451d807e01041708631003a22e4021851d0d7a21cc03e8f9f0ac201bc18c8f1310c2220442e832d0b8219544308237110221dc2ec807a8d7b00747e2881e86330af42f48247067a0a7c7718318803b00fc02082e1003901e627f85dd0cf61d0200ec631117201e4021851d0d9e00747eb883b10e6218444085bd0caa08ec19886bc87933e243ff401d917218c403c86cf0d4e010c28e806f003a01f4193885d04063f5441d887310c221dc2de823b05a20c3c0fa867b0bba0f24436474183ea14aa367c03d00823f247d288608d7b178403dc6a70d9d01e6781806f00fa00741018fd5008200f47ec80430a3a01e47eb885d00f6207c41d888110ee0cdc0fa8e0304b631f203dc06f00fa0074101803d0082010c03d88810cee20ec43988770bc208cc19b84fd03ea38d47018c7d0a16095c295827f9e9609fa03dc81b106e20bc19b81f51c6101e6037807d003a01ec1018fd5008200f47ec86a700f2006c00c8327067e0304096888110ba19dc35e881f107621dc2f0823303ea1d046ae8ccd18ee069c12c86d48e8308cc2f0825504b61b5463281a718991af6021851d10e601f400e806f008200f47ec82031faa0cfc4408677064e1a9c2de8655103e20ec43b85e103ea38043a087e5100a1af23a0c23309fa00f402187410f9e09fc29582570a1631fa7eec6550b7a3f6e35386bc9fab140c7ea4fd9858a09041374fd78cfe3ef2781c03f008219747814fd58ac21a047dd4fd3855209fa7e8c5610bca183a79fc3f5098a) (ReplayFast.packedGroup 6 0xcfc83f4f5b893e0ef47ad514b880611527e7c6751f9d3ed637b8fb4a293172c13851478a9a1a42865c23f0486432a3a3c0d5055e02ac37f87469ff31a447fc8528a28b0b5c08182e8a2871d142c7830ea2831a2429b513f8ab61794306513d8bce3c0a89dc3ad06dd44e62a082a90bf144de0e082028fa3174c335854d0fa21d12812c64b224240947b0513587760dba77bc3391ded44ce31f82e2a24b4494409513183ca172c13650bda17a2042897c54d0a1944b676f8744a2570b5c08b82e4a25309d413881d9048600ca893c3fd094e4132892c7ab0bf1448e7a786cca0d7172c83547d19e9e17da3aac07903ea1f443aa82f8803b15d400e808a8d2f1a6434b864c8217042c084864ca0f715ec83d8580a2430b641258f60a23f044c88ec2ff22371d7c3895119871a0d5408989b306c907e629381f8a22f172c28f5115800a02b2889c52f070918160698035009203d437c45ff8c0a17fc2d9406780d6019c03187a58f4a11a2888c5c30af9443e1aa8364a21b13d4767510b86ca44263ba8706a20f15fc882c08508f9440e07883f0a20301fc23e4ee79dce3b4287fc0eb07dd43f632d867f0d3943ee4d98112a1f30e9c1c450f78c5e18f421349b38eea1c524d4c15508f9269e4d384af096e26a24d3c9b30962269a87ac5f51da93d462dc8f50a1e70e4c37b50f1825242a46c750ef8b3e16c413650ed843200e4024813b1f0143ae23e865b0d02193220dc40f08361932874c51306dd42fe06f90bea1cf14641b750e5821a1932871c0f5022543860e281eaa1bf14642c0473380d2019403581d10e661c4c38290dd8226002c05550db888a04c286cc7330e09435e38080aaa1ab428c08950d381ee044a868c44f0705433e3868112a19b1ccc38950cb85ae00ca05fc08f017d432604a80df0185431e3a290c59dea0c3a861c22903d53d467a886baa183128c25990649db3010c76c50bf812a02da85ec7810d2542ee2c18744a1730e6c61650b78b061aea85ac6731eca3d643ee50b384760a02666c3a1199942c60df81d0a15f09940f4434f894e0d3a856c5c10d7d42ae31b8f60a1530534099505181c2031238cc1130e1a1c621a7c4df20a20d3c24890a7867e429618d8f690c7e16a436f50a38e061c42827cf8121450d0e1a1904ea1471e9c23550a1820e04c284fc12905ed4276335852c8c4b1edc3da8f95102a189284dc5cd1ddd1b562f086d4a1330ce43e050978b2a0c5a829c33b0da1189619986d30da2163c3128316a0a30cfc82890531ddd42563368faca127198c7775091865e08ec3f4508f865e08ec3db8f950fd1423611e8270854708f4151508b82b60c52844c1e505d1421e0919044a10b07d47ae45978dde165a3a4c7490eb60c1a296c6bb0a5a1b4276ec65b05a63b72841c6671e0142062c884848b4b1b84371863f0b4941fe33f86e0a07717bc81d507d8b821aea83dc6810a7d41e62f089c6848f0cf412350778bbe3c3283ac1e505c141ce33f865d8cba1a7a838c5a91be541be0a5812ca0db0b4c7b0434f869e137a835c1e50a3d41a62e0893aa0cf1a2429c4aaf86562aba832c7af0da13be62f18ef8a0c719a40918428a0c30cac168815b062e16547c54247848e37ca80ec23706421d8258ec0bd0bc60a024a5c76f0e1e044a3a0c1351c62042418d462d8c5a1ff21a7c34f15ad1bae1688f5c869f1d042508a530dd62c7457c815b14a60cac25087fb133e197c3438a531b6205b4718834f1afe0ad4094894a963b1aac8308ae28dd71bac544904f133d1bae544833504ee3e6c26d86870dbe16a47b48eed1fd21bac80e8b1d20bf07d471c474195ae0cfc3a084a115c60d04529905f133e41860ad87d50ed21ed47c583b71575417e19f8a88a0bb1974172505b8b6209c282cc1290cfa3dea82bc3b7017a178c1e7431185a20c4282ac14f0265414e2cc85a10fdd414631786370b4a1b7a827c5ef048e1fba826c6690246109a825c427084a4126332836ea08f0fec21350458cd20b92821c24b1dd9410603f83f0a07f0b4c172503d829a04b281dc3410dc940e638686f4a06f07942e58522a06b10ac0aa83ab08f940ce1208eeca0630b4c326502f8cd61944775502d901e1ba435d502b8b7a195435d5029848237ca813c24b204b093422e502383b209b2810c6850bd61b727f2c33d1fc93bae77584850b0e163435d852d0d991efe3df87bd0dd23b7c35d85830d99407e76f84850b1a1b3280ec0bd19d1406e2a084610d2140661fe8422a02f14b47ed50158bda14da809c1c503cd40460b2831ea01f0d5c1c1500d830e10e2805cfdb1f1e0c42804c5eb0d0a0e941d98536a00f0fec2115005830e35fa801cdf11bd60f146655001844e080a7ffc8070d753ff67af84849ff70d943ba806c9ff31f0c3f84ff79bea37ac21a8d5a9feb1ba43cd4efb8cc23bea7f9c09d01813fc632d84790d3d3fbe37487f29fdb09047b04feb85460a9412282069fd302740634fe79bfe37d43478dd88e9b1bec3a682b09daf3b5c76a4fe5848e3bb27f1c19109f13f8609587170de53f7e3328f009e7f1a0c04284770c623cfc34f4edb813a3b6a7ecc09d01853f5e07783ea9f9317bc7e2c67f0db93ef615d82b901153eee1fe84969f4b0d047c6c5ef0dc53e26343865e9f0703940624f79831213ea7bac43f08f93dce37684f69edb))) (q (ReplayFast.packedGroup 6 0x8a40f35221845a16023d3c13d06aa10d41b387a708d5475e1d691d68a7b1a2429e521f809204f437b508383ce420c0f4521d8cb2147a14dc60704ce0b32050c24905360282072c0e51fb1486e07b8143022548660a486f6a42f171c308521582921a3c236521380761df437b800906c948460718ff287d717cc1f5520f804a0dba906c15501de3b62905c0eb016d3c2e1168f0aa413029405185b2a40f19948724ca9832e32a2902c0f1045a182c166520385aa00ca900c0e507d13e860a68fa0a3ff1a1c79b50318d6a40c27abc16102ba3d5a8fec28b0ff3038c3fc51fb8c6a18f434f510187460e12152c08322010a7615285a905390a062eb82809e1b126c24e840309c13bde7868ef6a3f30b4c82e4f0d8e46205c78651f7900a1f1c28851f581c23f628f9c40309ae125a8f8c0bd19e147be11d87e4a3db179429b50e3826e438a8f5c44f026143962e1851e821f043c87251e9811e032c05651e780760e547c051e5874a022a8f1c04d1f6947862f983e6a3bf02448e84fb79f6e47428eec71323b71d7c18342758766476a135c26b0b4209d2873c3ad21cd476e0aa91a4a3b300b410150cfa19e11aa8ebc5190af947562998206a3a70e9c1c151d181ae02b28e7c091015947361c78376a397129c8e4c3fd0939471e07080c2a38b0e941c151c38e4e06da8e0c0ff026146fe1158f1ea37b0ff424c51bb875e11f2879c04d21e5006e00d8021011546e60e282dc8033006400f808aa1bb1bfc86e511ba23604528dbc3af22d90d661ac836ea36b01341aa8ffaa36704fc86940998132026c2d951b1888646a2003c037036e1c9c394870d0dee001c0895165844645928d7c08502651be601b86f8a35b00dc0a1839b0df146ae3308ef0a353053c85051a787f6117a8d2c03d01ce022a145c28b052e16ca8d1c0f722314366075809b016d02be05790d92161468603f808707d1467e04280870a6615fa86fc3ad21bd46760a7844302611bee37d875f05fd1cde02583930a4e1bec39b81fa9f73044c7dc84688f0f041c79c41d3841e06fc0e940038f0e3e040018376a01f0e848074f0b81e23c2a8cdc28f233308148cbc0290181465601d83971f01464e21a8b9ca32330dc2758c40a31f02747ab518d975613d45d4518b8b5a09cc5198270a31318cc77740b181ae02c28c3c141022545e61d791029f7f14042818a29944a28a42a48a26979b2f347df8bdc802300440e84de59bca081a06fc0df22f14616020803d04e5460e7c0868f0eba0c1a861c091015528ce2808507218528be5198a2e979b086c10a8bcc900306fc400517da2fa1bd28c0c0d301b62d8a8bfc6f70dea1c0486ec70d21b945f63868114a2f730b427a8c36a2f302540604bc3986a2efc5e184e9177930d661a8c2709d630aa61ac4f509da30d25c5cb8d09ea2e2a3e8c5b70fa128ce2a18a32a2ef289c2a28a2ca2eb45d45a0854d168d45d62a2854916852ee62858bb8a2e703641594bff988e30e43478bfe986745cc27a84f3186545ce61484f1184d45c62ca848aa2df12bc8b4c3f5090d459e61c8c3109ea2f2286dc3a906dd41ae1d490fe853f0bac14f4f3181d60fa2791c6fd0de52c1626a8b04899f1b2c7d784ce91e30adc30748cd8762182c881487b82c6057c01948758ba619ac3a247a98cce41aa02cc04900b232d229acf3108d1112e18287a908d50166026804b19da335422585330a6a21d434e80590096335466f804d19da112c2998cfd10f645a4679487b809633545bf8b81009a33b4225853510ea042c43d4875809a33b40258cd5089614cc67e853500b22e045bf86370cca0bac66f8cd3119a33cc20d887519d5114e2e58f008897012c66a804d19da2e045bf8453040e00b40e488f108963c8c09848f1809a33b40258cd508a6081c016887b19e6016432d866519be233467e83a70af9233632d916890f7053c86d4453809a33b4044808508a633cc2228387005e04c2229c04b19aa337c1138cfd00b21184347863110f501660268ced16fe2e0402c866908a6042c096804b19aa2dfc5c0804d19da19a402c844b0392111404288cd040d01660258cd5009a33b402c88f1029e3c8c66f8cf30a661a3c67e4059800e0164478812122ce3294867d0cf0f4523c68b78669009633540268ced17022dfc478516780b201740a6814f199633cc8b3846ca2df048c0268ced074a0e84043866908520fec2008130a2db03bc1f447a78efe1e9a8b4c68f10f521d6285887491e304c4017810b0a6a0e1a225c44b08a61932466c04d19da113c67d8cf3009633542999169204233f4466868f19bd233647884d5119945ae08581349e47021c0428f22a2d314cc29a869aa2cf013467684f509d633c467d83a321a2113c017813100fe0fa28b2c1c103cd458e112822d0a79410e16c9042a2ab14fc8008536a25f148c1158f009ca3194c8974e0f8cfe4552645cc8b1c1e095c728516181c23fca7adc4d5098226aa3fbc64b1eb5092e2d8824b049a1fda8afc2c50c1d457633b8744a2b7128435d51598b8a424a30bc67507ea185a775d0170d99185e2518eea8c2b185c2cc8614a2af195c3574f418d763d047b15155867e1b7a8a9c66f094611947f7c6bb1fde1a427bcc3d9076e17542dc84a30d7620143fe88070f1a3dbc37683cf1ef212228a8c4d70dc9453e3e187fca29b) (q (ReplayFast.packedGroup 6 0x3bcc83045e18d5a178411d87ba8cc7198c77847ed89fa194c3f692e28b771ab411b85bb0f754b8e728914706c6118421151478ca6451a55cc3d915713cbe25383fd12ae08dc18b8a2102b219a4091849d03063cbc21552e1875610aa77fc237062e28840ac8efe8fd71fac78c490585a20c5c3ea82371209424e1b1842a8b9b173484952df8cc21aba96ec23d04d94b6e2608f98a5b314c421452d18ce219442c7480b8bc24b422c7c2d1065a431c7ed858f10154b5e2cf85a70c1d4b5634485ed0a714b4e13082670b654b462ef89b0a59f0d141a552cd86a63cb41a6453b8bca14ea95ad00f0a754a5615e8344a50b0aa41a951ef8bc247ba8a4c2412291405e94a8f029017431c80b458f8ffa163c783880a928b41dc4a251418bda45028b8c2d1062d122e16886ab02b64adc2459170a25b042409a501d864240747c786c08fd7179495a458b858a0d4a2c2c7eb0b0a162c89686baa4074a14901522b8ba648aa7c8c5ef1f214b2e2dc86baa5930ea41f752c782ca136a962c07f059918b627e862d20554a4619b9290a5730ad495f52a7847a4a9a364c32d05a2125c24e84ad02b24ae436844a989521b22840c8030ffa3eb47b790809f531f547d48078a56b170c95a52c383764b061d883e8a05b174c81652bf847a44c28a5c4d7229545c68b88316a57b42444de52bb846e1fa295ccef5062d3d2e7a58284a177089c1044f0983ea49c22c8c5950b223c243f447eb8d4e1fac7d6880f100642ea95bc32b05a2056c91f500d8a0615dc6234f77857a3dda269c4d320191b262e286c8a56b156c3075279876e49e2959c4db0dc14ac615e829ca55f16a413852ad8b863c0285dd0bb0d75491e9229247092d4aae0b183bd093d4aa62e38270a54f0ad413890c9054540be266902ea54b0cc49484b418a9a2d02951c11d05c14a8607b911ea53f05fc0c2809702cd466e112919aa53b43240be529ba3e6169c78152999d163a4c3478e68a30b16c41dd83bd230a00ca94ac5a725294a5e26b913ca52b100c26b849ea52716c424e51518d0e4542372c63f0dc918960ad84cd0c4a121a948c5e10e892c162698b04935717844d5512da25a1ff2947d28f09aa1334586528f9676132c58c49ab8bbe26aa91ccce5032e37724acc959099a253222bc5e92471101622c8457080a0e127b8c6b10bde3dc2946c68709ae1b82945ccf3031e363a781c4d71e054a262f58536a50f010c020852292a71a1c22a453d929214f44a9528584d605ec170509589fe4252941c5ab0c994a0616b864ca4ff0e7437b509f8cfa427a93ec6810a6d0a0e0258047050549ee0cc8cf4a4f3178c3dd527780a6015429f47f78ba21fda93ac165247949ce0e08204a4e317442a4866d0a55452e343914aa4df15243368692a4db17542fc526989fe49a27e5c02f00623f2a935c4ff0bb61eea245c765091616447d652578a72495c29f52698cf23eb211fc2d5047d499e2f586850a7149967e08b1ca47f1ab43d887b71f5a3e542c98316a1671f7c39d90b2999337ec66481a71ab108fe11f923ea4c7010401e826aa11300bc0b34ddb821e059a6bcc66721113556135816f05c1353e34486c499c703a405b4cc19982353c0d38dda998b33146aa81a71bed32a66718ca91af1338e0c9818f19c51fde2a485f88497092c3fb8f60a4c31eac2fe525f8d0214e292ec18501d220ea92dc06d0f120f821c0c055070200ca3e1c7c30fbd49660a781309bdf37bc79c845e9ffb44bc2bf8f009f9f3f3c1fa84c51ffa203a92bc3a70b01495616292538b8e184a928cf3d0ea5493e709825b192144ce3179132a04708fc811409f813e3d82926c18919c9492e099814b05c9143e2de86550a1d4926922887b0932126c2059247877a00ca922c4090776125a921c03300aa4552920c03106ba455291fc1d9039948f61698fec822f0eec1de887b0066045c0bf520385c243bc135816f09391d867ed8f8f0ec1165e1db8597163942f62a690bd10e909fe0fa827f240544962e985b710ea1534892523b8a8a01e291cc23d0b8e16ca39cc7391011405e80b8744a407150c03c4007827e001a225c149089500762b9801ca1d7140c87545af8b5e480a816c5b9205948ae2dc922aa19f050c86751b5871a46d2057c20f015d1cde10a873680070134001511f8282447a406c6ad10191e9e1c887a69def134c77b460582721812883c3b3220d1d5633d87549ef312fc7bc4f3f810e3cfa916c2d1245945562f59154a2bb174c8ae429b845a0a6a90ac39f24293e860288fa0a46f0504869519b81c6466a91ac391221d07e610a81f883a308640e8434f895a0d3a919c4c12131475e11591d6a1d30ec4874523182aa46ea8e0c14b2381437e11590dea3ab089c8ea50b1841e42c2728c5b71ca1462e2cd918aa2270e9c889522f82123ce289fc5c3227d43461d190d0817f032c05f50af845242ba834c5b920d141de26a90768fc719cc3f147dd8ce61f723eac6ad0fa944de111913680b3011c02c50378cce40da40fc3a3103d3b8e0e08ee28a630e842984e0180823802916c237065a0c3a8aac68522a9480e08780a502cd40b6816915c85af0b5c901522ba02e457279dcf3b16393ee60a18fb8a11b0adc84650578996415a914c67f1e551fbe120833f0fdd431e2c18589218d489e31e849ca44b0dbc01580b6a447) (ReplayFast.packedGroup 6 0xff446e8a048903076c363848105d212942c281e18ce20b4435684a707fa449c091866908560eac1b78359248a1b24256858903c23e622c2c1db0d8e0d22252c1db087b1b1c50242e983b6045c36382e90ca610f459e87b9143110f62598f99101e3bcc1a4843d0f720b44848896c887b0b4484889c4869308f415a8af122622812174c2e903b61b1c56d92e3022d0ba60ed81170d8e19c4250843d0cca12942c2834910221e0450c81e50246237432582e88b0b1b1c0ed843d094a4ae450c453d8d463e62252c1db022e1b1c16884b31f32203c77984812122268a240d2b9140910f636381db15b61b1c08b84a103b60cb433882d10d5a0c242598f9915e222e445e881109fa12947d68af909020b142e391ef13461f4450243499f324a4425989b883b7076c253834886db1acc893843d09c1076e1b692e503b60d244858667104e20941fe812308560dac17082e503ba0b5c43d83bd09390db60ed92e5061a0b4433881170ca24b940ed890b0d5a24dc0f092da869319c4196865125ca076c08b8231069216242c187e502b624ca1a4c3b50a5a12f44a1430d8b7a24da118c4a312650786334812309fa204c40887c71f5a0fcc21583631055076e1a481db03c2079481b842105c107860ed84a7065a19c408b830d13f5076e2c283490462194433883fd03b64ae446e87f11dbe3e649488f5a83b70ff433285cb140221ac162853d12be08ec8f786c902b216c4877827103b607848c28119085605fc1b681b9234914f616285cb0a7916161a492d10ca20cb433882d1114a16242c186b90e8a161440883f30f02237446b89fa91bb1ea480d904c91af056c3f248a58692194408b832d0ce20ed44fd87b983ca164e09182e0869319c419681170ca21ee42de83b506921284253852d097a2ad21a4c593024619a4338832d022e19443dc85bd076a13f4118834907fa449c215836307560dbc92284ad1f32204c3e3882b8a22073c170434982460b443568309114a229c56b82c50b8e1f444cc9291069220440dd8fad07e620ac3f6c1df05c11f4611e827104da02d405981df03b2117441547b98f72129c56a832d0ce20c3408b47b98b2608c408b832d0ce20c3409186690ce22b5435983fd224e10ac1d591350d9208ec172864915da115c4ce45938462194408b8671065a27fc27e85bd076a164a2f0c4a72379164e2c984a713f5164e50089fb07fa164c4af92910bc2204a2c9c5c7058a14f611e827104da02d429e43b58966128c296430d82b64302118c671065a045c328902d094a128c25085b9061a048c118815920ea048c3348ad507fa449c974849c8463048c334832d10ea203c77988110f02204c3d585d30ce20b4435691ef062e08c42c987b91f5a0fcc826842b08c20eac34885410a920b9431f899d06de2bac1ab9014861b19c419681170ca240b42528875101e3bcc40987ab094612842f985b90ba64b4435687d102b20c344fd83fd093a0f9c4fb83b507b2425a3e8c5d30be60cb416891ef062e27fc11885cb0cca4a1c4fd886b12be0ad41f389f704da0f640ed85f71b6a150443d836b1e01129643a88110f021f442779146822f0cb408b8875101e3bcc36382d1094a1fb44ab88d716723cbc25381bb1dfd235e36387ed065a045c43a880f1de6129495d89568fdb235c252c6c7022e0cb443a88130f8e204433882d10d5a129451088dd167219a409184a70fda41d45a248dd8d8e129451088dd05a219c4196811710ea20443a88951101e3bcc4a28b4525724af2252c32d022e194491582d10ce221d4408875112a23944252902d094226ac186867113fa048c83a81230cd22cd41fe92eaa12f30bc3dd4e5182b626ae1688671065a194408b902d094216e443a880f1de6204c3d587c71022174c3568317046227f43dc8adf0cd21fb24a8c04b00920be24a6c237127d1ee63d4913922611296328902d10ea20443c088130f8e19c489290bd0fa239448a380dd05fa0bec8ca87b909492516196887510221e0440987c70ce20b4435684fd0ca6449485e87d11ca2451c7d680dd05fa0bec1cb83f50a69045e57192ef065a19c4184811708fe251416285c724c6253411e89fd115209b4138913103be076405a80b308ba20ac266815b094241924a6c11702b647bc4cd4945a5de235e9728934905b425c2464117822e2b4a415c1230cd2413421583ab01160dbc0dc802f253d0d2694891ef101e0564374915b02fd045e08b82c50b8e1acc1fe84a7069217a411e826d04e202d4864853d054219a40919127257e3c6421583ab226a140c22b453d847a17a42e390c905423c64175855b0cca3c0490b836d07d10d2697784a707fa194419686cb0ce20c241a289fd0cd2048c893842b08c20d8c1d589ab0e8a204c40887c70f021a442a0920306921ea40e781df037606e446b85bd0a21045e97792e50ca219c4345894d105a20ac48983fd094e19a40919127085611841d58945102620443e387810d22150417082e5039e0b549248117037606e44d4808b085e10fc0f182230a7a15144a8411787fa19a4253812308560d8c415882d02fe045c43d86c906d616242888950a5df1b1c573480b865a202c3a252ed86de10aa975d1270d924ba621583ab2269178611d85e125cf0ed436452e586424b423f6c7810fd94aee16892baa5c712cc7cc880f1ebe)))) (q (q (ReplayFast.packedGroup 6 0x47dc5dd50b9a1720e7c1ce8c26a17342e461b52dd8a02141486d51f79766149c5e24be997d2311a611c5bd0caa47dc8154be997d2149c61152db8a162f62968cc47182a142c5ef4bb997722f127abc5ad0c923d5a2ddc5bb13e94afe1d992bd845a18625dac5010a0e498a5d0cbb504aa2eda5c9ca3912360c844fa4b7397262dcc0c78ba0840b089c10252938a06141c94952bb86c610a2949c2c9057a0812244c3b709114a4631d86330d3d4a263058352a50f124426f52838d1e3cd27abcf571ec12ee65dc8bb0a50305d40b4885ca4e3192431982e4a0f700e410c8fb4a0a708ac82983b320f51436283850524e11206240850c97e72f7c5f9825716d949e61138d5ca4e321ec6ce5263845207a292bc6470c6649461d58426a47f1a7c1d98f6aa31f041c8c7523b8d3e48ae1d9857aa42f0ebc1f7520387621862762cdf91d8a13b476951e59bf23b3427a8ec4a3a7385c12b8c948aeb13cc2788ec28ae715cc2ba808aa37f33c41e58eb6a37b15049564c4d9d8e3aec1e28cfa8cdb19b46264a2b8bbe28aa8d2c5eb0d0a49da8b9c54910ef21dc6ff5053808246fa6f7c63f1bdd123619990531dea3c121dcc3b9091941be07f906e9ecb01548f24f59843a45ca142cf5d24a20a1241bc2d1106d07767f48cee83b307640ee46eb86561baa3f1cf651eb21f8a1a8c34106a1457e30f8fda9f8319a435985ab077a4a0224fc6b32506127a3b0c5c10ec1122626584889dc308ec58e8fc11dc143163fe86be8c33140c280857c80f701ec30c861f218918663a2861900f5456e190922ca2a316e47ed51438cee450a29cc53f0a720d6c8e94f93847a3e4a8a7c22b03d1451e6bd818f19c944e61b5842a9f2717bc7c9508b812e00ca596cfaf165907760ee8e011f5b14fc7d685389f1f3e3c2524a3d92420c8451e501d99be35dc0c78dd88d5b012c40041b38d5a06ca38ec34122a116fe0ad908b0c56121a1ebc3f502b612320d9c4cb02b60edc80e87670f660f5c84841ab897e0cbc0ad83b7035606cc3b387b322710f5e315848c836706cc05e85e3076e0cbc11d86ad09fa3cf43c6901d0b7e2c7414290570b6e08441eb91728357056c1db81ab0e3a3d7c7799139891a18ac7824ff98cde0dd42ed8ff8a1df0594853501f8252407a788c66f1e21432e16286148b7f13f42df508d8b8e42320e1c2e10386093a85ec5c722bd41d630690750c1d425e79e8f48892f138424b507581e20fa2589c4bf1625407e05e8cb48fbb15143ee4ff98a8a3fe2287c2190a1d3be67b7901e8b7f16fc77c506d82ca4a4c8364f7f828a06dc7bf82fea0832c74531503f822e295a816c74b055d3c8e08b891c9aab073c6aa41fd9e4607f22c7c3210b1d407611d9278a03748fc246500d867e3cda38cc0f5026e1c627ffc5430fe91d8611b83210ec120de0948836901b3dbc783880c9f9f0d0479b4fad874e08ac2c041dfa26e077c92b4fa38c0e16ca7adc16906a53d2e2f786de9e5f16e4938914f0d752ad61db8ab49e030ccc19c8a409dff1cc43b84e518cb61a7a6edc6590cfe3e8a617c2c525512d16211817708511ebe9048dda8da7428c87146238f5e188c86086d30f6a18642c18ffe967b02740b34b35878a362a575d0c919c92b0667d818f1b2d2ad62ef8fce87930f642dc84f707921aea515c66b0d99147e332851e8d9f199434184710d9d289e251902a938b072c16e49ab844a071c143820287a71e341e94801841e200232bc6570d85267609189578cd240fa4a8c3f509863d8a3e2c50f0f8a40aa4a1c123206e250c6bc836b2195253607a86f8928b140480646178966185a4a1c5cb024640dc0f282731af20dac05982d6920b0ad496e48f18102160246ec13f0df1235e1a982c5107522e63c78768914b16642d082a6905b1a14944482b84560b82413c087208120962f39254901708a41a947d98a92151451347d19ebe1f623e7c32b062d1b26168832b030e0c5a35cc5c120391a8e1ec8ac08ccf3c1c3ea45f78baa0f642fb45bb865225ba2c2c1f51e9648ea1e8c5eb0a724a240f88371050a0f4429ec78f0e85122e195848a894b08ec18744818f8a1aea229c35706dd0db67798f5f10590ba6332845283c3171c2f488f083b70f9c74f41178d8e045c0ed81e10a7a0b44196880f1de6120411b81e103b61b1c3f48ada83c3076c363867103c2202c17481e10ca61424333434987b217f2174c1db0d8e0784196880f1de60ba448281590d96129c1fe91bd1b3a12741de83bb117a0db20f0c11725b60ba40ed86c7129a1ab41688811069213f433886531f5a204c24085bf03c1120617481db0d8e24fa0f0c6530a12076c3638671094e078424085df14190d2617481db0d8e25341a4867103b61b1c168832d101e3bcc18b8159057a17a436584a707fa46f46ce86c90b620ef41dd87cf06db2bc445c8665140a0b5c1b643498ce2045c17481db0d8e204c253834915f1120635683f30c4e16143dd43498ba60ff42c283e7069230bc1ec8abe869316ec49f42e983b61b1c33882e90902193c32984a51456449c09184a707fa10ac1d591350d9208ec1a489c4894b1b1c0ed87b91409120633886c703b60ba4240880b094a199e33884a707fa1b1c0ed8a05224e048c33481e1085627141d5823b06b21b222c2c59525cd129617488110f02076c3638671094e) (q (ReplayFast.packedGroup 6 0x174c2fc494d809225325adc0491fc128ae25e8a2a96af12f42ef8eea96a7096470445bf9f1616542df4b51834206646ab4b4f998e06746534b4d8c9610aa581c62f0c7a10aa46fc64b0851230e0a28d2a903719448a942a780a6013c2d885a7054d135626684d51185114e1d084528f2707448669236889717d41ce874c84371a3c225404181a603343c99181169e01045a880e516c5010606987930436460407d8b6b019a2d3c6ae8b570d422d842938041009e463c40d4041800e1404281804111be142c5aa481b81a61e4c5a9879301a6086c0668b4f2302206c0c58b5e90370a4c7c14793819a43245bf46a18a06141488046058526030207dc3b101f50dde1aa837686cb003c1b24421823210aa10dcb8921922dda003cc151776001a0fcd0a3239d03e61c98f8081870a4c06f403f822a1c348e14007982a2f64003403d81c607e2003cc1510364b7485c803f0a02141407c821b000e181461b8c2d16d645ec06d8421171e0dbc01b83a1183e013429a86f501861c3401e91b31759181660a881b0436001c01f80f925ba42e42808505084218145fd8bf916b62e1427a80db006e0dbc1d08bf7009a14d437a84350e1a2e5c8d9803d1745181640d8c150842086c003863b0c661a8401f80f925ba42e43028793184e2e345b280db02e61be407b8baa8f271924319868f05ca280a302cc150a021414319836f07424b7431d86a1007e013460c8c1709ea2d3210dc5ad0a02166c2818507041a1814110821b042a2f445f08de503d1181610685030a0e2ff4109820717cd001e302803f01a6305440d92dd21721e4c2108007171d1e4e60a92dd0f26181401f80d3006a03e485c8b0323c62fda3c9c6050c7618cc3508c1510361e4c5a6842117191e4e302803f0c7618cc35080f9182a4b7485c8b030f262d363478ae48f272e6460c4605807e03e460a92dd2172140c61a917b0f262e2c5a68bfb04422e6460c8ccd089e18145cd4b99844200fc0698035009a45f25a6c03f182a206c96e917b0f262e2c61a80d3006a03e485c84f517f21a3c1108b4d09222e6460b804d00da1e5c235842f09b52e6601f8c150a063334227860517312d3601f8c1525ba034c281918d169a03dc02686f88f273054210881a87c30e6c1f0879308d1206e60a85010a0a44ec40d4ba787223ed240dcc1525ba206a5c4c0d901a62d625b1c18716a5206e01f8c330b46166c40d4a2f809a012c5f1481b90362b943069175188d03e60a3814517f5030e61b9193183d02760618095812a02740c140438a063efc5178b750a9a28b201fc03f179230545dd8c1517b22e9c5bf804301f128be2818a2f1f7d010e07080c51fb218ec02189358cbe137a07cc59b0b46183440d8c4721424b9a049c5a30a02166c2818577257a184a021c4a71b3900fe60a804301f2305405c8ba7007e140c2988935183a191c28085050c662eec213816d094e05e41b7808909be200404980cb01a22d8a400c63b0b460d1c36f40938a0e14042cd85ad04e207a42818531040e20041e28ba917ca2fbc6028b6301262e0e108825904f21d1a400c04716c230645c48be317aa2e0c60180350736050c12d88009777140428283ab06dd2e9e96e8c14970f03d41bcc2f3223d03e6281853117760f141bc4043982a140c07c80430a622eea021cc150a02141486d8c1517b202e401f804302f230aa021c0b916062e245c180d1008e010c280850516c2023c1b78c2b00ee02241d58c19028605b442e8ba71eae03cc25590d3170e1c441288bbf8e0602aa5c1c503169b14c460b40f9982a03e45a6403f82ee00fa5a6d2dd1861253609b894c81f7140428180fa96370e4490c43798a02141486d8bbc81f7182c7b540f9979a30541b88bd90a02140c283850506de022407c80fb163503e62808505182a0dc49748bcd17820dbc0448421170612ac20b8bd9178a2efc5a680d1008e140c28380f9164203ee10391f681f3050c01b838f0caa40ac6118803043646b4036801301f603e43bd837924d247325ecc5010a0a44ea5e6cbcd18291b0619086c0979b16ac05c80d1008e010c2d686490a02141c282863324ae00fc20b816d02ee029c7b0836f095601dc04483ad006603cc5c382e523152e1e32485010a06141c0f49087170e4bac5ec91ad040e2f32975d251180e302c10d91ac970f49445c3525782f2495a974c0b9182a128401f8bc8a4af05d4615525193ce2834190890c9857191c28085050c6649441b7403f8a0214141b7807724ae046401f4b038a0614c2444c2f31111133e58184ce983b30ac1e28c1c890319542de8480a14330c462184e9187124fe0a690a0807b0144083803c926b0f1c1e58c16846324fc1188934a5cf45d457252e582a646ea8bac5010a0645d2845c0ff233900f62838505007a422a6aec225051e3572971c09101aa02aa0fcc2931fe500560fc8527002a0dea949c04b042a1bd2940c00d015549e6324863305ca28ca901c25b21612dde06680d916ed00fe01f92809f3f168c2cd92931f3e49e43074f9fa5c6166c7cf8f77044e480a971c63b0c664b8c34e4b758a8a150c57b4b7196ea061c0c48b70a47f0cac4fa5151809e014c15347e18bf21f848a8401d8b46166c30980ef00392e5631d85010a0618cc91f869c96eb2e540cc8b74a5c7140c2838227040d46262cd9188a3ef) (ReplayFast.packedGroup 6 0x1d4c2ca83d298bf0ea48814c5b8286051c0a48d0c86b300dc8bf40158dfa1e0c00a429183820a441d685191c020d649694c598706403c1ff842896a306245a84085810a4b12582c0291609314e0e482069293248c0948948824b04940378187031e32ea26cc4d9099e3a72625d1fb0851300e27a8db496a7274c16889e496770ca41988a58965b038c0454b0d961a317c06a8d1e961b035c06e8c5a9617376473b84f51ce92c1601382dc844f014c113808a95cf08dc8b84ad599162b5412a825b19052b565a98c7895a744347634a6d8672246a522c25b0a17142c49b49eb81060224166499595122a0c1ec8a7c92e336a46da85f51b81202e6258cd104ae314a3f4c4ed09d63b0a3edc5a10b3245423dfc3390676256a3ccc799066a0cbc19d8a448f7b265419c89708f33256c1958339132919d625f84bb161518d62608b04899f3ebc267462d805600c412744cf899e2cb459d4623866613040ad86228c4b0eec1de80328b1b0b540f4452983ea177419a823b05a231dc3f444d3843a3ed2262c3bb1f2510c633787cd0f02425429484310d2112ae40581e8882b080c113869c8827498440943f38cfe3cdc7cd923b0d390fb61f68ae90956104c26984c507da105432583f3094e128456e8a59151e12bc1688a0720ba2bfc328862d18062bcc3608d79128112ae1f684ab1601104e1f688bf1dc2163426984c507da129c206841307f6192c1f984a109ba190c7048eed02b205cc1938625095e121c52c87b10f6e04a43ce87231b1a319c6c0843b035e48d488491e88c4b29b430bc1290976365a2c6c3ed15d1134e1f683fb15a113161f683fb15a20fb433e8a58890b192c82e43ed87f60fb4242867513f112161f684a7090a27ea25cc911064227aa242c4b907da121425983f3094221ac62c862513c912164fe83ed890a105432583ed20ba2b921f6c4b9090a1054325905d07f6129c2508ad9159a185c1f68abc897312ac31e840d090a2bf432e8a04890b129c255863507e60fec56784b909421214408880f102a1e747af86ed09a6254456d44b98972131459c44d395ce119427c8b1109a61f6a242ce03162e380c2508b110cd612e4366858d0da2119477c84850f7a1ec427c879d032210e231ac4a707f640bc56184130c6a129c25087990ca2204440787810dd240ac9658ad315aa2b5c8de8f108f33194433583f309421efc25c87990d9a1ff485b47bf9c06129c58647998f3219443358465097210e43df8fe30da140be25083f3205d424e9708426a10b11c457250798bb2174c83c45bb8b760cb419b895ca1030b8c16a8202a0e303d48c3506d806a03547c05065a216474282cc8fb017a24ba818c05303823daa813c5010cb21932287c2210a1d112e10f844aa04b0d2c11482e2a0231a042ae86590d393fe61d192009fc3052437d4fc7844649ca7e0c099016d383e19f90711c1d3efe0dd81b90ae53ef62b4860c9f2f16f47cb4e159c3a38542938e069f4f19fc34f4fa181d20b327cec4d119f53e5e32a85109eaf129c78f467984220de221bc67906ea176c26183b707ea10dc1e6486790ce3d5a286c8670a1915ce43385729f27219c7e04f6590ce3d9246bc86711ad250e43389428497219c1254f9190ce491a1c0c86707013db6433925c9ed7219c9244f5390ce490a797c8671f410b5e43382d69e3f219c808487b90ce21ea785c8671e153bae43391289dc3219c8134e0990ce40926f7c8671f7920ee433883a8223219c088485d90ce21726f2c8671ea5355e4338fa69a57219c7ce431f90ce0c7a22ec86708b933364338f1e8067219c019408b90ce022a159c2590565312e12c82551895331e64682571c21029605283be994f191c849800698b3219c813864b204a3bb40ac832720c9190e323863d0c8618d48b54c3790ce0ebc7cb41959eda06940ca8d5a87c304f421a83c507c120de19588368b0b17742c24c35866a421258dc04d163530ce1978ee0985b192c6f746ad80721ab2615c6531ff118b632a862c8d83170436045398b4e14e2611c4c720b130763288f2e86ef0e341bb460581c618121dcc3f7077130661a08f9297cf0d045f34c158cd240c2602c66922552f361fd8bcc87a31a141e845978d56165a316c6a70c59300e355908089a719d4269427f8ba209fa5fdc66924952fe621790f08b5f167c8c245ab8b5616ba5fbc03b23692fbe334914497cf08f47c84be390ce0ecc1168fa696cb484c38080ad000a003c5b24be19b2633dc0c78df897b3364c0cc8cf697ab062465746898d1249da5e8c3fb08e22e2a442c885117d2f0607a813722312eee317863508b5221643588a1115212f45e08bbb00aa013c44284e1189922162018897110a045c5e688b4978322a45dd88a1097a2f04270840320d92f3602a805108e21a0c22d4bc180aa013c6264bbb917e137c02a804f09aa31344504793837e1e4a173c66905cd2eae2219054975309649714ba386aa0e341b34b9b837e074c2a281fa97330e5401d80db028a1bd25cbc03501961bca5c6c083010215fa5c5c65b084d2e2601b803518b10b8e33482e296ff219c045822d0d392dde4338f0b0d392dae2e1856924390b9633482e105ca08a40e281e896cb00ec1ca8ffa8d7f128435f4b639c16321412d8e5280f70c8403d4b618cd21a72433cfc710cd163e33b858e96bf))) (q (q (ReplayFast.packedGroup 6 0x48c031818506a6048c13282e0813b10ac849920f0115018e03181e301c2048c04e430385e60c0a1f0c3e11d920e4c75b43e1873a0e3c75e43a1992231a40cd8c6c83c7018c2f983f100c6048c0f180050cd217cc1f08d1d209a0fec3218c5918e60e8268ec123030600143c38c5918e6349a62cc00519090f860dd81230cd2340484382cd0c7e192c32f904d212622146ab43a1884a0f841d08c5898e731cc380870f21c635ca1f0cd211a3e348c27783e09a07438c08a81431add340611482e098e747a466c4c498196035c65c41e380c6039c0dc81e3024619a4843864b2126006405b41e3824619a404490870c960b8421581e3244902060408c7301ae03446244c7398e6032c661408181a6036c0668c5480c7020403140158726005264fcda3199606646ad4081810220ee091883a80c7048c0318184993b33c40c78d8a98a3314464e81931945313e0a281391a052d06152883a961b40ec06f4063824605fc04b80629573033467845538aa634522aec5491681125e627854d157112163c3817e80c7048c33482e1210e192c16a842b03d20dac031883a87c3348468f8b0d1a02327c1f08d1c804b048c33485f30aba2f446948025030a060c24283b308f626743dc82e1210e3014115864b085615ec0dd80190116059c8d29135092d12160918485209900960918669016a3b8c1d9847b0f720b84843822b0c96022c215802522753b8e091904d084a192c1ff90e705cd34a62ae81230cd24174170864b05aa10ac28c914e99b70ecc23e455d8be615723f0c5b90ca21f824d3ccd91b9e063c6b9455d824619a484382e10c963d4a1f7c3ad06ae114c2ae8384800b00fc00242ad85e61bea04ccfc10132018e03882d6800b00148358f930d4a3014771847b02621a2c2f9812305c208ac1d9899d055219a41a98e9d1f5e013c2bd85190856129c0bc816d08520ab41548063161a1d241f742ad80aa013c34584db1b3e0dd415689a710950ab615582ad190f1d2485046d39a52321c66d86d31ae942866968d7719121b4c66f50958276341a83dc4cf1b3d41ae7c986a5210e3b8c2f9800502460b84115863f07660aa433483531e263a74027805520ca15ec28c842b094e05e426e84cf0852367e7598ebb19f63b1c64c83551b3d41962f692769f2717cc0028ee302460b8411583b3133a0aa42bf8f931f5f3a748d292ce9f27048c17085f3000a08ac77183b30afe421c31f82a90bda49dc74e4d699b6a35a46f84e9d86a6055474e4f53a1be10aa771c6691dc61a7c31f90869dc700fc2f980050246418c86f82e09dc31ac42f592091ea51d260a0911b060d0abe3a482ae9bd301541d0808a9ad3061c6c54cab831e3512285c0471955095e12b850a9ac703d40954d61a01e0e0c1ae842a9a0b36640c78cfc8da7023c3694c65832e063c6ca4c51832e063c68245539a0e063c65243f181de485c09180ef25921092002c0051dc217d48f08e7481f3013407c43ef819e0354628403f8c96421a004c13f007d0016770821f0bea0aa409186690be6421c32590651dda001400480c906a63be411183f118c900260a081150e261d7c18385530d1e1534388877f0e1a00dc7f18f81252600241b383531df2088c6b484171ac50016770821f20ca3bb4843864b0bea0aa409186690be6424c00280c907de0d4c77c822318cb362c1798e3e800b3b847d79065210e192c09186690856087c0a081150e261d7c18385530e221c0c38680370bea17cc7f18f81252601340028de91f2641ac77c822318ca358412c80aa9bd3421c6f48ef90446359a6f4cee31bd1419677085f5055217cc843864b024619a41a98d39085306ec1f8c3f1259210a2817c39f23053f8e08a894d0e26154c8ed4faf83624a127c9c1230cd20614835842a9ec743fc8358429875e10a2771c0551dc53b8677092849dc7048c0c28ee302fd3d7622781349dc7192c091866902e6025c215835705ad3b86770822380a6048c0dd81b9210e0b8478c863f0c963b8c111853701163d941d090629dc339fc77082a91c123d7477682f31c8d3d760918d409df30534778cc0502593bb60a0911d02293b860dc8c05025a3662761c14f08f93a760dd808a9487128c5214b13896a2c4a726c39506aa4192716c66905be1932712c26519c5387e0258047197d38267048e1f043e08447164e1f9c12387c10a8e4c9c13084c110821d1c49380e71782111c9d371610a82211b89375e6e582131bad31c60e08f2c98df31bc1098c709b3f0e546c6c08f20c936062d984950f5d26ce4d98ba29af3051483d4d43829e3d9266bc22124fd334610c8306999f09949114cc7851e32ee1128202996f434c18587130ee60c8a658c4651845322e16d8c2c99070cec19c8972989f2bdc1ec8abc8d2b0bf417b813d0d292d465a78b51030e06346584b4f989e2d445a74c4f996e350c0d38d9e9017202c66b8c4f04b6333a369c6d3015531fe0a086f898f305dc77843c7989a0f1c1e18cec98ef32941e28d3698cf086410e8e0a96c72d8c3ddcc7f198d0dd66528d090332341a142c1f509a20dd414247b38b8208cc35383b70bc6319c3dd87b3100a3d8c30e907c98cf189c30d8f40861f0c8411b85c122be0c3a3a9c23d0a02172c2d9407b846e01ea2cacf071dbe0b44196914287a70fec2378428850b02f42f18f5d050a) (ReplayFast.packedGroup 6 0xb7481345678ace022a688cf1d1b9d19e607a867898cb377c6a9819b1b352e5e6328b969a1f025c05b4d0d81ba05045fb4c539e32314c1734d0b8a7e45540e48f1a8b1b16348224437a3a610da2c6c58d05c1340e16b904499ff35646fd819d1b41142e024850a99f304946a34ce1a48a2e6265bc089220932ce9109266994f172c7fe4ca1845a2cb2649c1451e6509ce2cd85ad04e5323e85985fc98e70ff492292ec98df098c13485b298d7166c2d68270922b167c82d490d8b324aba1c4c3a5071110de4878915122210dc4864c5f8cca44e262ec665222d281650289fb094627f262dca6f07b2298a512c88b07b2221a207c40f0a0a0dba3ecc5f30fb215345124c599a3e3bb47244c5589462b62628c3b31ef9313e01b803b006a3172285c04d0a1531266248d45031635f2624c191030e36ba5f8c4db0ffe47225f6c9fd07b227da5e7c4d702cd2e660159088972f33e40c98cb2971306446c84b6596ca061c0c68d9496cb35240c98dbc96b3001c1358b5917da2fc45228bce969b0e947ba4ad3887e14fa4eec633194d230e4618e6b1afa0bcc71b48c3918635d41778d6691870bc417a8e28917f18dc5a6405b80b6093a200c40107fa4a7a282c5051f9522964f5808508f91fa606d839d1f69146e01d80db0fd101860248060801f484c452800e8557011c155400f80761bdc38080ad001e3fea155c08f006a1bdc28d8701055602aa452c7012229225e90480328fd30e547da46d384321d222d5c21d0e91157658281668a372e5c38480be8867149c4ee4061809a012c6b2402580a6089404540058be6048c002803f00c200941f38ef91cba349c72d8dcf01b612aa012c061007e009400281230be60f9c219817902da349c72d8c851b5202c4681443380c200fc01284a7000a048c72e8dcf1a4e35cc72d839b09ea03d47dc842f0866136c73144d999b236a40cc8d72895713d4004449787b222820cac19519d237840c78d7e88531fa456940818be626541b28dc11d520c2c7494061807e009425381230cd217cc040817902da03b4680908705c218fc3259063085206e41a38ef91bd21a7c22d90df256601821d0c141028639da0fcc0d7019633c2040c99d007e009425381230cd217cc9388d01210e301417086450c7e192c16a906318be125c0be8b3d01021a7c86f81f918c2345401a83a100b2350469d83f31a5907e6966834d05c219a40fc80090fd216ac56984d925a61ebc28d84aa89b30a5436d834483f3136470f81f91bda135226ccc5b0282375226ac03722f9125e32280e904ca42bc166851b1f820a541a643f3844240ba1d0cc5b118500fe2f983e707e600940b68005007e0e8409181e287e700fc1a943a182f20d4a01fc5f322f200fa1b2c5f3092e157457242238052016e0168166807f048c6808025094e17cc843863f007e013c02d817902da0d1c77c8be31aae11bc04e8061899e13740308ec6813b197c77e4061899e13741d08e7d1daa365c69f80d7028208847f1405b81c634041a68293007a31cc16680b302f900fe843863f133a048c6808025082e129c33485f3007e06e40dd817902da0d1c7b2809d00b60ecc5f1889706ca0b3481b858107e611c426d84cf09b236cc1858e8680b7027401f8ef9068e00940b681790376421c16a812305c2340420b85f30446016c166825109aa01846848d31033e3282030c0610da6050408a87110e06430c055808f197101860308c490196339c65b8ce089ab31ac647819f18a9027601f81b9024634040dd8f65068e00940bc90870c7e105c25386690be602741d98be306ca0b3481b858107e611c426d907a86cb0ecc2f9865f20ca22fc3c584d508e213846cf409d807e06e40918d0103763d9477c8347004a05b40bc908705aa0b8420b85f30446016c166825106ea0d9401b83e101390d9606b83a080b70ad44529082807f421c16a863f0c8a0094253899d02460b8460292711a02105c966834d192605f479c803f00b60d945b28f3907660b8468086690be6059c1a2802b003e2e6435e8de505ca14543d786db18a12d969668f3906ca020401b8b65022a00243888167011a2e2464e4b998b0215fc28a8ee097131c0c1ee8059203a02b47c0821319010d960408b891c3e0d9467f8d111a1a343c685813b05e60e5410986fa86cb2d9408a8711189e0d946e48d531732374a627cd511ba2371c5ccc0f505e6084c88f43658efe1c0c1ca91e706ca31ba02dc2e124e219a415a829517320b9201fcf3901024b3462c805b18c2313c9668d391a5a350469a8d1b042600fa02dcf3901022d9408a87110e06059c04680ad00b531660408b891a2a2d9408a870d18b1324e1a692cd0be605cc13290af01d20b3414a8f391f82145464f8375157200dc5b2811500121c3464e8d0511020f749494ab981b62ae2639c0e3018131666f18e1f03f21bd25ccc5150f5d2d960a0813f026e35320fccdc51bad078e72d8e4f1a4e32146d492370163035c0fc409d80b242840a081150e221c0c7c082210162326a02dc13f022a1c3404e8c891936078c02d854d0e912cb60278b2c86cb0d948e843f199d6339467e8a4519a5078e09f81150e221dfc6498c95072a0da204ecc89192a324c64d82211731018e388870323d100fe1cc8b64804b048c03187ed004a1ea433481e3037206ec01f809c83c7)) (q (ReplayFast.packedGroup 6 0x2d7a16fd13704160b5417141ef845204320f1c6252391049689185fc821b16340f740818102368c6ad819d1bf9020616f8187031a365a00dc01b2382078c00d841d0be604948108081021a0d94972893905d23e9445241e3824a04340408939003647040919231204232dc7d283470412230a086c125003604348e090c903c60e260b7840c83c704340ba801a821b0204086923106a504360928fa50036470404090210be6043488382a5018a144a086c1251f4a006c20f841d010240842f98389076631442bb810d194e166436e86e3067e44cc0f14389824a3e94828801b238205a467c410d87663ff42bb4081824a006c8e08081021a05bc0ba8416821b0494040801b2382043449c817702e21032086c081024a3f142d185a720fe19fc00d86b107120cfc20f84111f761934086818087130d1c83f4081803602040ba835284d305bc64f41cb82ee0d4a040c1251f8a3f242d485990d62006c33f85a304e2408420e841f0822193416790fd04d2072c2ae406f96c6430a00dd055003601bc1c481730102049420bc93908190d961d9878a80df04941c4893900de006c0748081204217cc8bc9107082e025c6878e2518ba0d9220bc08102fd01be1c485f322f201ba1f8c197032632d2037c1251f8a168c2d3801b0cfe2c3483f838901021ac4037833f21fa1a640878fbb253d01be037857b169e13cc32d847b08f222a45bf43c782e6327a1c4c3530103006c0928081068e1b8483f862f0c7a05e481a4081824a40847d280812462006c06f85f302d6441c67c4081803604947e2816b0b4e05e424d8fa501be34c45ec403f878e46fc626401ba0aa006c01f8081071217cc8bc812512723e948109107114a105c1744389830a02062f9803f22f2049449c801b20420d1c37185a50b320e2420b91071fbe05b40404389824a00fc1a386e10c7a18bc00d9034807f0d4c01f812520420e247d2801b0be60554918905108fa32dc883850b0756330c1f8816d12e2082407b8e090be90fc664d8fa520a22c0c36e8599121a3f7c1f84b05972e33224d3cd5b1bfa069c66549399a423e3477e42e985d20d92497cb6519fd17d664d8cc307c217d434bc0d501ae396a2fac94d18fe35da16ec2dd1c750fc60f783f0886f04fc0a28d2c881b2d3c5a882df9a96064c6df401b807e049483f801b0cb63f142d1867f0d620b7c19f8185081a129c086864c85bf04947e28599003641fc8d4867f0cb6168c358810f0be60f9c23c847b0b4e16a4810846102da3eec19f81bb068e1a740b38019044e09c4106822b17da10dc62c41e396a6157200dc03f02fa060c32d812520aa10342f983e708f211ec810907f1f9219fc34586b120a20cfc0dd83470d3a006c64381e2838b2c14063412585be2fc409282a51fb1049609285f305be34745f88153236211f466d900902d207142808364838b071436c85f4838b2fc409282df09b605a40a9847d2012104424a851d19b6347c20f841d0be634748d886b1038a14841b245f5824a2fc40b4834c838b104420f864d038a21ea16fcbf105be3c4c7f442df824a048c16f455d96c624c4497891d12720a1447d42df824a2fc423c91b10be605a416f910317da3272249d1471bb90b7e0928f5b17e109a62b8852305be404a0e5c2df04564382092c12521922fc409281730395098e16b82e68397072c4ee82a517e20494687816b09261b6c26d849502be0d4c04b826304d10d962ae8d0506ca3272249c12517e205ac6ac41f99a0a37fa092cd530bea072c65b85f31a3a2fc48d88155135205b41a38cdb169a40241d5834122c2082470484db0926424c3328c9b03f204941b28bf68beb17d40e582a517e246c47ec81948beb17cc0e5803f1a3a2fc48d8815513522d341d58bed1d6e34e46c58bc11d5d15766ff83651be1144e6888d05134e17d464e440f819a034c62b42dd85e63612086c10d0ab9072e6b2833f0db643f433f8bf10d6200fc34c83b309b6124c24889dd0856043c34b840f05ba144c0e58d8098b335b47108e4905e631622aec03f0ab935961a690fd08f619fc9598bf10d62124c7cd83b30be64b1c01f81bb069608b400d4d59a36206526a9cbf109b612440c24285866a0a12134c2691e4d327664e8df09aa3297405e897a91872fb44618cf112e602f452343f196c641641f84d4d8cb61a726a4cdd91ab60bcc6e64d478bea3aba6a2c137028235da5b9c1290ea92dc65b88b7297ef39fc7328ec91d7a3ad46cc813b01ba2fda09cc139028a35da65ccd991ae617d46c54cad85ea0bcc7364cab9afe35ac1778d768af715ec6568189195532b665c8187195933e64b88d2309b217d46cc819919f92fc65f884a709b5321e69180dd06ea08341158b63190d02060408d2297e333e415285f31a3a00fc5f88bab1a8933e682a8d4719f206026a3d0550be60f9c01f8f1320a235165f68d229a6300fc694c6c71409348e6788db50332362a5eccbd91b7534861498efc96ff03a45bf418b8316368c6ad819b1bc1326e6428c9b0bea32520c5c18b1b6206446a5418b8316401268fc07700e611f2661ccc31a4d34761d7882708f933e68648c9e998735042fa8d38993f327c6618cbd031e352a661c189030e32d25eac0e316fd15ee6a98cc30332366a092cd8b1a720f844a6406f99f204945ea806e8037022c00d857b0046) (ReplayFast.packedGroup 6 0x5b45598746948b001c2808c4116d229145ed4b9586a61404283864917be0b8c85785ad172a30bc5da4bdf90d64a4423d83530c7618cc34e9291076634ac5ca4b0d800e0d8c280850325a22c325e9c27316d92ee65f488e696db001c2808c0d188e2db45228bde976318ec2d185010b36140c319861317ca1a725aac25504b22d525d0c007071a0e5460b4b85a0aa0fc209fc13f028a2e12517c5ad0b3609bc00383630a0235f2023c0471aba28ba5aecbb117722e8449b4257800e14045ae8bd304ae302a5d9c07700e20fa2107cbb1041e2eca5bccbb7028e301a023c04d008e2de2613c007072a0e5c6134be5845648aa5ebcbe5041e2f5a6cdcb4f08f936561cf921e9afb4b445f989369ab3168c2cd8d588c3301dc03a86189a8f179c6a34d7587fa40d462d4d6f8c023e8a655ccab05e231726b6c13b028a356a67ac5e719e9359e16585a90b4234ac2b6860d07524ab26acc4431ab135963598f2498ff31fc7014d6381da0b324bbc97f12ee11944bd4d5996be3b0a5c4cb891b6d32b671c8cad1afd354e7478e8b09de3a226a3c6152222184a598cb311d412fde5fb8b009a6b412c1d684249a6311cc0ab4d1f99062cea68ec3fb234e3d9422c4215842a03e2689cd45212931be01b803b1a69317617a8e2e928b010c4a2440f881e31bc63a43d387f60e8c1d484550c5e0f4a489c5a11f85081629982048acf0fec215436186c20fa21ccc9130ace3b041cc8eaa971b31742998b8c92270e6c4894d11828205146894913872a0e7475845658aca497a2b3c397073e3ab223bc47708ea022a259c91b122612cc48845658aca159a682c22b03cd17c629785f0937f15242a689be92a70fec96c895298b70ff42134ab397da280253bd17715ed206e62d8a768fe72acc1ec8aca8fa33c4440d87f30b0e1f4267fc3e7058133e62e18fbc870f00c41c34cf58b86184a668c65125953326791893c998b19443484a379bca0d4a3fbc9e1022e28da3e1cacd022e29221adc7c30fed02961ad80a4998719949564431a4de0bb42184cc18c7e1a7a657cfdd1fb6170449b47e18a921f825a6c15316990ade2f482b724a50abe10e82ae8987130c58a41c983921052654c669208a329e31f869c992f3fc41138d4c9707023c5c14c87806e40e491b4c7f8426087471347478e8e39d2637c40f0196332a632c21d019e31fa62fc6330c8e4aec0034c5d874e467c1134c59843a087c733405b8146016a624cc4918c9300e4ab8b991a0510062008c589713300c6d1429f8ea608f414f4747992a396c69c8e89171236d2214c21d0e8d1006214840098b310a46fa4c5184560432159c21d056515b62b6856b01152ea65d48dbe8c0720bc304860323f92ea67318c991a7e3a4473e8b89a46e428c5d44b319d3e13bc7524949875a089a3a0c391073e3a5a31ec293068910066fe84e91be103ae30180ea832703a46378fc0824346ac20081211e3e133a090c40109c2048418e817f0302470406f840c82431004270812116623b2c6fb8147032605bc8e08c971b22034c0db87270dfe18f419e81911d4518f66fb8c9701a647046c88e8d0e82252431e82592422397a3a0cc9704a202ac0478fe919e9064e6fb8193067a3a8c3a08b888327061406f8e3103252cc6598812308023c7c5024b3188022cc40c284e10f5a3f9406f815d1a1e01fc09883f09663061420084e1016a38c43d68fe516333fcc1f84401963219a4091840096332c6427084cf140a3b4a58cd127024227f231ac6351662134458c4adf8b7a2b7a510ca2113da0c844894c4d84ca07ba60fc22121e503ae30482c501d518f68e08192884718f421144018802109a557cc1f155d23c604188f08d471a8c57d4aaf955e294a60fc33914a516ee2dd89e287e705241f9436187520e8c1b041d783ae0b8a186c5c106192fde546903f15f90486270812097e3194484e44e78642242a160c2c123c9048609084e68aeb196c80c44e79bf23b342758ed289c70ff424cc4e109310b062ba8df509de37c2090c4e3024103ae0758fc0824337f42788ece8237046c09080330582408a271c4e309ce37d25ecc59f0b4e184a5ead2e712892e6e33586d4972f045c5254b3b934a2cec54740938b46166c049860c96ff364493d8db896cb36146cc85271ad5225e1118b99020e225a4ccc9990946268a5afc3b3075e18425a9ccb504f235aa5a8c3af24012d3e1d983af0c290b1e0038399071a307a160c2c1058e022a589c0bd0a512c365f488e085171ffc1454ac1809e2f5214bc2971df91a8e3518ae8934f0bc46964939852a0a3429f401988de11cc00c44e59d8a13946f884e71d8d139627284f31bf91bc62dc86f0832733140c98d91031e33d23dec32b066e1ef2461c8c31272066c0cf8cb4927332f40d28d4a918733a46bf81991b6122a61aa838d06f50fc64d383f1158122960cd8dba8ec73a946c981a519ed1b8e6548cc08dc305645a846998282334233ac4c10ce9188e25186228bef16e42fb4625871a443a2fac1371ac50ffe1ff8c5e83bf07940ef43d18bc60f422cbc5e30b2d16fe10a8b9a8b4b12d42df444b81ba112a2cccdcd1ad6063c66a433b86760ccc3de41938326065c6574571a51e15762608b128a2719642b8869c8a173ad46a38e5689373b1c87a8e62882f0154019845d06ae10aa174c7631e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x19a44cb833505be0cfc53f81230bb22b0c2538d7485bf265c5248f9b15920b7c82f465d869a29242f38acd0ca22b1419f834114fe265c09185d91586129c893817f030a0a943e492551a1d176616888a30946424435c8f95126220244a1902b158d163e562858f133a29fa2c7ca49065a19dc3e1865d12621b1c567804322b60c842c785d30bb23e5432a8acb1592202440b8ac71faa42b43688b6b0942128c25690311585197632e89f88b2b431c2ca90c48cbb228c8438005024618fc56587ed0cba0b145a78e9c89f31ed4376879f22de13e40c38f7a900304a46c78bf91c6204bc6fa8db7031233ca3fcd13721011f3e2e08fda8f331e645ba89c70a9a27223d7c3210e8f1d1c4e64799938626fc4e04747800a25b236ec6511fdd0a8648982a08d870d3401e835281032c6404046a18b7a2bb234ac2411fda05cc954465795022e5c56c442d856e115c417842c880f131c2658b08880b101c1d191011e9a1012326ccc9124d19260948b648c8f298458f81f5135d190679f8f44800f001c6b245ff800e17fa31dc0071add064e00381928c07001c3014633800e38b2075c00701d5186600388968b67001c77045ad800e360204cc00701310a4600382908b47001c7e0459b800e4b4a2bdc0070f5d143600392088a0f001c7b84457800e115a050c0070141140e00387f88a03001c60a410f800e043a085c007021513b60038bee8837001c20d4319800e0c62081c007020513ae00385b2893f001c3264431817a08ec41b43ef83ea16621e9c3ef08b50cee19c915c86072cac5888b3f14d626e455182d105090b9e529811715110b1e32892cb10061e0435385d10a9210c460e428b8a8629ca139c9d903ea284a137cefd000e038c145426d8af6348462442578d960cea0c5cc9f1a42062a107c6371981072e35e8c96822344b45fd40fb875e0f4a049c2d10f9d010609d804080fb0524688407b8ce21a52023c9991335010e2e0807a8083084c181401d8cb6312a00cc2192541001e319859b000e007402189dd003205a4361807c803b0074281804300a6015430c804123ee22ba020c0430082011a03ecd9d114d011e00e80430c3201440278b9d031e2df2021c019000e2774091850d0b3618cc3618a04808300742808503116a22bc2a288aa803330f4003c00700e201dc1f4801d0c32015402985010032001403e8b0c803301dc00e80930c32015402985031771001e2cd86331dde010400c8177000e011c20c80fb003a010a023c01902ee05ec08881232315010e5ff804315c9001e8c4801902ee011c00c80410b5a1924280859b0a0e09c4433841910d6001c84381ec800f16b42cd82710c9214041368b59148a095c5aa8937000e421c5104111808200640b888670832048c5e18a210e8e2eda003c007232213ac96d404782f600660888047041e044400c801d000e0d8c3238633257e2d12088c5ad0b36011c138811116ce168c2cd860f1451044632485ad0b36011c13885070a02453c1738019008218ec323863302da127c088404782f2006600c80470396083e93c8bd28087310c5e484eb1871006602381730086083c0748c5f217e338c01382c9003249645b8420f8396140428390af1451010e02382c50c66191c0208f630085072e00e92bf18bd011e02085a30c8e166c31980470396183c5148b671ec631aa0e5c01d0a02140c9448576822316b42cd826f0b4618ec36e8c4317e612ca023c5a30b36184c021c01d17aa310c61884ed17910106088820f008205dc0bc927904e603ec5b640418222083c020817b02e203ec5e98a33176a301415a8f8310b90106088927924e2083c07d81cb01f649e493886a1058e011c00e85a302e601048648043217a2514671420f822200742d186490b36083c0bb8867208a20041a386570c92411400e85010a0615dc15e87991821083e2cd86331dde219c088864102f605c41078a33176a301416182b5018a2172107c11110ce19040bd820f17a5190610792710c8104fe0138ce280832f145fe8bdd171e2eb4020813f0432321a107c01d0b4619242808503257e15dc95e91670be649547cf83a7176a011c1718a21041d28a6623801d000e0d8c32485010a064b441738a28841f2edc020820e8c8300742d1859b0cad072e8c58b6c8223072c088426d8b5a166c136800706c614045ae411198be007431d85a30c8e1924320859b0c660d4c0b68179145e35640888b510c252da60a08c86945f16b42cd817904e2007428085030aee28bc5b3c6490a02141c82281ec928b009c5b891a1025921ae00e85030a0215dc2d1859b2512184a107cc2716f2083a3a3cba5031a302232bc60d1289083e32b820f036e1cac3ca83e517ad195e003803b00da3ed43c483e51779007600e865700e21f2494846578e8e166c32b801d172a21ac5b481691b3a2d9c453c8bd1f62229a5b3c01d00aa2e843a3804f000e306c5bd8c2916ce0d546c64b698e8e2772435c747172a05d44ee47478c922e5400e8177208a21aa00ecb950e8e18ec319929102aa2ddc5ca929102aa1d1c077863b0b3618cc777869d003a485a3a3cb950c7618cc9488b690e8e14345d89290948b29146044bb18b36195c5ca85ad176209b44ee8175187a2d8c1184747972a4a4431d86330e8e2da65f1869c8e8f2e542d1859b0c2605dc0bc8649208a) (q (ReplayFast.packedGroup 6 0xb3c8088a870d4a006c4c78b731531046681085eb15a502be33490730b1a1a740a9857280f301c400b867f0e71005e1a0833f068e02bc1628017150e046403c86850bce14fc8108efd252e113c33d41198d0a408477e86b1259a26ac17c8031005200b408c9297179e327c22791ed077e18ea08cc02d20421a142f382c5026a136c4f6818b000e1244303860905823db45a691ec80f31a142f386b124ce14fc29c8563070618b431d4017815e0b141a0833f068e005c09f80170a4a3c5c05782c506820cfc1a3898303ea17746e68e2f023208cc3cf873f0f9a01e43478e4120aa16646b5803d04fd04664948909025204446b5401789fe02bc16285e702321a9c0388341067e0d1c35882a9064e4a5c89e8efd03be12b402c81c30ca20b1c42188f9130a26242e083b709461aec7a0880510061ff431583f907ee49ac3a887811ede08e411a807b0912005c0ac870b193e044c837844f18ee34e4075817c858f149478b82c5068e07d44408cd50b3202f4837861913ce170c17241c3932224b454a81c31541077e4c5892b15222a7c0e1c2330b82165a09fc991125a2a6c0fa85dd04661e7c39f8751186a0b3c84389f0815f04641a0833f015e2a1c09f81c283b33734722818d032e369c3618cd483870aa40e18efd03b212fc67d80bd131e00144ae41c3954a2b940e1898a83b3261454a8a93038716e40ef413f867e02bc5438f17068e0d0436d813f13d602143c581d91e063bf41638bab089e3d140e142c7831607e480e85991732149c17983851b09076619f8119068e0d040578f17027e27ac0428a8702663bf488181d8827f0d1c19f834100e2046419380af1e2e1b6c36c83e7027e3bf4163435b83ea369a163ca8703b22eac0998e31026a021c017878b0706070e0e18ee683b316646a48c9d03ea26444c5898f130e13cc163413f950e1ac47818efd027e16640fa89911316263c4c289890ca23de209fcefd150e0aa45d5844f027e15dc3c585cb010e18640968881021607d4327898b131e26147bc8988827f3b9c0e186190b96265409f8ec90d1e39d20e1c88110ee149c0fa8e710d1e2642057c347067e0d044f286850bd63bf4358866905f2499c29f83a72442070c17084ed05c641bc16a80af0b960762057c1c305c241bc17c9267045a3bf47d08493203a16641798cb51abe31a412d808f015d0766291835706b5070e17c92670d0a17ac29f83a7244208b477e81e503b214547d086850bd6408435881c30cd21a143588633020641bc920835b8b66327a0e1c66902fa14340e185ac85f308943fc41df86b63c2208cc33f02321a1c36c862f06820d1c0ef82cb0d5e27cc088808083bf0cfc08c8685150e3c5c36c8341068e0c9c0ef82f90b9215dc1f78b750a862aa21f7c92f0d862c1217cc2a91562264c55683ef0a9202e43fa41df82321a1c3178341067e04cc042909b151904fe4c88aab15ee2a5405e8ffe82330d1c19f834100e204640ef82f9027e17344f245438a92150c555413fa0de02147a2813f02590be619f8a8c83bf41bc16282cb03be2a32136ce3102fd04fe09f817c83bf179c35885c50b4612a430c817c82330d1c19f834105f22a1c08c81df0b9217ac2c28f0306fe088c4ca83e704d90dfe8aa92cd06fe32ca2c2d0210b0a26541f3826d092246aa2c2c4db2041077e77e89f30bd6161416182bf03be4204170853f24ce0474666458593d62ab454b8aa722060f6464e4119868e0cfc1a082f9150e3bf42c28661023219ee02d8c9e82334a5c54e901f152d016e16482cb058a1ac41118b9900b6455496692670c0e18ec2b18ccd0b663ca408c8d308cc345644f24585932616142e4898d1322263c2a681f9045a23c44ae85cd05990be61a0833f068e149417c8993132217244c685450b0a15dc77e81f88b0b45644ae452b86823bf217cc5251e2e0d041a38efd07dd09fe0c38da680e30d0419f834700a2013c02991a500e22a1c42283ef110501c61a08347064e1f0c03886c7112a0c8442f88230b1600144484071a34a01dc154852b05f20c8440b823b00e223a443e88350b162bdc3c5827f0f522392038c585058a01c22c2c053009e01441f7883080e301c4029804f00a201d403b82cd0f1616141f788788b0b08ec02987a9000a239c47181f50a8a16146e581891f510be603880750cf60be433088588cf701c403a88eb0cc31984357909b05990be611d82d10cf607d42ee879f0e7e1cf43a88ef305f23c14029804f0d9114ae16891a500a6013c363852b11d6216433d81f50bba08ec3cf873f0e7a1d4477982f91e0a1b263648199197d14ae190852b102f20fc40e858b000a2152295c3210cfe08ec40b867b03ea17743cf873f0f9a14ac2a08d4c902f469443c88310b16001447347c380a20d1c02784928e731af47f88d2a897312e450c425f8b821f3c39c825e8f3f0d341a983271fa51d5608581348da300144b246c5905608ac0ba826a8d73156c362916521c9197657b80051405176600289fc8b4b0ce479d90768b1f41bc64f42df8d8e0b7a216c4a30b490b7e4fc88a30cd2163c56882df0cfe3c4c8398e0f132e1a7400d8a7f0a822b2c19785611f7e2924564835305a23ea43aa82a903321fd216fcacf0b1e2b4435880051596292432e82df048e0d042168a7f12620cac1908e8085bf29245668651158a) (ReplayFast.packedGroup 6 0xcfc00b807903be044413f86870d6225b4002813f1399016e4de8687204217ac83381190a7e23342278b8900b61d1a13fc2a915b608ec16890910ece3cf458e8abe84db17242e682e48223077c26d811084bf0bdc346843882230d1c19f8341002e01e403d81df022240843638b39137a2c5c5898b488223136c8108efd05a21b1c1818111170a101c11cc401119a3b5a0efcefb002e01e403d823909ae0d1c19384a704be08ec1fe82d10552077c0c581591e0a1d9c1368f3d000a41340918b1d16460a9446b426d8ece3cf458e8a0c84bf0d1c1a0807b0472135c253896d07fa001482689cd054a0b1441d42398a560d1c11c423f894e4a6a11cc3f1094e077a088c9cf164a2d2c1428b3280f7044403d82392536006c893823e838748e40e184d71d2108fe088807b06820d1c25385f303be3bf41f38ab31939044603d83470222077c11cc4a700f5077e837929b04d904461a0834702223bf41f84111822201ec03c801706820cfc1a384d71dfa077c5088969203e282a0efc4ad058a327c0ac84930d6e0c840f992510862243a088c341068e3bf433486b103be1b6c2f586d707e241bc088810b12a5077e1a0834700e201ec77e8f030222077c16282cb07e220ec2488c9e83bf3c0c0ef89eb010a11f489341df980a0be4358823f0b5e166c2c9407b80f2005c1a08347064e01ec0ef832104be0c8411c823b05523bf413f80050bae16e44388a17141221bc32880bd163a337c665873d0dde051417d86e90fce4b2c93685fd09e61fa212fc33f0d62179c162825f122109fe11d82a9161e28544a78b1d0e7a3bcc09187d505c20564132817c8473258c47f8005058a26da0efc079002e01c41a0833f068e3bf435883271bba339491c849303123a4483783111b5a1b6c7ca81070c32202494f85b50d7d070e6ee924d047101ee0e1801702b61adc03c82d100e20cfc1a386b1064e01ec2f38ae50ca209fc6d686c303bd09fe1628a2104bf421c31f813e847336b4718849283e70c8447a41dfa01636b424985b50c3101ee0e1834100f61b444dd407b802e056c03c82d106820aa4193823b1e0a1d9c3b28f3d0f561d443c08b1d03be16e42eb828105063d242fc85fd017607c40f981f50a820e7493388ad0c8e194403d925a83bf0c9c00b823b055201e4168815b1e0a1d9c79e8b1d1629070e00b807900e20d041a38327094612d43fd81c3015e077c338865109160fd411c89691ef2258211cc0050246421c48089b505c20b544a181cf06fe27043cc87c483bf2bdc002896a815f12d425182d1047602ba0e1c2c5002e0c9c25a84a30ff601e41688341038615e448180af8ed6187405741c3858a179c00b807905a20c9c25a84a30ff60d0419f86b10ce2194424583f5015e23f4343813f11e902be25a84a302b6203478287fd0ed21aec3da85871f1501e600b807106820aa419380af00f2070c0ef8239058a097c25184b50ff6247212fc97914d2248411d865106421f3c12f89d90ffa073c78382e3059e129211cca53047200144ec4239894612d43fd827f101a08e43fe8cd1124909fe4bf86511ef225d211cc80d0ffa4b2c815865114e2250c4ef41df80f202bc00b83410552077c1628a6712f6248c19082388217042c79c4239986629720e1c67f00f202bc1a083470d4a070c52984db1e55070e33f801b038508d60c48dac80f302bc1a0834700f2408411a867f24523f1452982970386006c80b864107e108d603c8341046a08e494b81df83be294a11ccefd14ca29746a88f9c846b01e48108341068e3bf411a8239080209fc3439297104e101213fc34702220fc211cc23500f20d1c11c801b054a294c79587c90c7e411420c84e484730d0477e8079068e09fa11ac3411dfa01e41a38235047209fe80b878707e108e615287c9094e139211acefd080247845299297046901e60578341068e1b6426b8efd00f2294c00d81c303be08e411ac9df13ae08d4373423986823bf426b83470222135c00d8c9f092233fa0efc00513b5070e15490730d3e18c43278541119a276c16084a11ea2175c4ad407986823bf4057801700e20b1416582c9038601e448381df046b256c05e89d483870b141a08efd015e005c0e189231aa2077e1908ce483870d0400b80af1dfa0b141a384d70386298452d891f08ca077a0e1c2c506823bf426b80af002e0d1c0e188f712ee077e1908e8b20aa124a0e1c017015e0b14154832704762c7439e8ef30dd20c3c48e40af815e070c2548a56838702bc96f81c30c7e421c4f041c3815e179c19f86b113c204fe16582c5068e19a409182e50b8615ec2d1817c815f005c1a082a9064e294c05786c7130208ec2eb867f14c602f458e87430dde1e3c3f38a6f103612fc1e785870bf6150434e83d10cb20a2c53a40af815e1b1c53740af94a6005c1a082a9064e02bc2c485830b0e16dc09f898114c6206c25f80bd163a14f41e7413f8b92293a057c2a9015e294c09f85c914be25f42f180bd07b2323a09fca531302298c40d823b0bae2c743e585fc815f294c15486c7130229e411d85d70a9a17e43ef873b2081005e19f8017147501e66ed867f015d005e09f8079002e0cfc352867f13de006c728413f802e19fc03883470cd241cc34e83b3027e1af451b413f802e19fc334869d20e601e41a08541067e0c9c091904505ca))) (q (q (ReplayFast.packedGroup 6 0x11403891a500ea01dc0fe81e8853f005c30941fd808a1012038d2df11e50116011804503fa0c9c14f827b009e01041ed8071015a09e4423429f8bce33e433f88c70b7a19541ed900d24aa221c424889910520b4414f427b809e010402a80531c760f1471f41fd804607f4022c8d3009e010402980bd008a216c1a385e9054107f603a8077234a07a600b8d46808b013c02a90030082014464e818f078a3612011d2df0802013c020832700a601444508f4310262044407878107de101c2188023008a0f146c58e3f05e62252022c05500a6014416e8894804719ac37487c70bbe1aa40278041064e0154029805100ea01dc01181e90a8215f466285e50d1207f41e2839b184238ec16e8213111a20642de804483fb015402980511d6e362c71f8435111107a62ef86a900aa014c02883e10a7622b447084fd0b7a143c0228d8b1c7e0bcc4474045809e010402a8053008a014406883c50782361471d82dd0fae04ec13d81fc804719447a386a9009e010402a805300ea01dc292857d08aa10e42448eb7078207a40118cae83d3013c02082b7017a2132011c05500a6008c03a830d03d224dc93582531c2912261e285271c7d10e621c90b488ab15143ee8439878a3b22218c4011169101e027804100aa10621f7c04f0082170c1f78f77017a21621f7c5c3227e013c02083ef1eee02f442743ef8b861004027804107de3ddc05e885687df0c9c7a1880f0dd2101c1f7804f084702f402043ef8ca2170c3658f77103a0fbc83e4407864e3d0c4088781080e150486544199cea0f147384407856e1944339804f0082014434990b50fc60f146c582f3017a2102200c055009e100401fc03f114110168ab88bc88031b2c5e684e087f3014c02792b087ef008400f8fcc87df128444243db8bce46940278075057a0d047f543498baa0d22167d0f7208e0b3c21243d1a4723a421e5c55b24cd0efe3428d0a870f13e4403429f86420a7a1bfc66905ae127a1bcc4b510190d96483832113c10c46168867709190c3e0a280d909a50c0e25391c902d21092041cdd91b56063473e40798106021c04480788217042c2239054858311c400d429f9f1e3f6a142c62f08450a064d98112842f05c467b40418082337a039d0e3219a085a020c05300a232d402d804100e60a0465240738246014c028805b10bd01060288cb500aa33b421a8cf3085e014c66a807300ee0a1414f875d00821a2c23e429f80aa33b4678838f00a6014402d8819196a3354109813b00b23e0444583db110d0a16029805100b6217c65a805519da10d4679842f19aa01cc8dd868b00821d6438690e302463292140c7190be909fe10982f316b502b613f8dcf053e35cc02482851b5213640cd819d01c2395473187ff1c9e04ec160817502ee321401a82f71cb61a5c05682810e021bdc66b8c7f18ce399414c81c120010bde7c183411e1a137a056c2851b5209fc6e782c102ea321404880ac858309fc6e7829f050a13646b98da90336395472780fd1a4e0b0464280df0532389c63f83788583349c13f8dcf053e0a146b98da91c9e03f4838871105ee06e4160911e85ef09fc6e7829f050a13646b98da903363954727819d1cc60bcc71382991f0644dc72d86971c160a0487642c19a4e09fc6e7829f050a13646b98da90336395472790710e221c0c070804f041a31fc633822100be022c14c8e6504a246642af8c50850b09fc6e7828523ea3362142c27f1b9e0a1413f8dcf053e35cc727813b0582044c388816b0e0647a464242c184fe0b046e742e5a3ba41c2163c52f21f108161d382050a660e1a160c29f1ae603f407a82851b510a7e0a68f451c9e41bc6938da901ee0a7c72d82c107160ebc1d88e5d10da433c21790a8858336a4160870b0f060a7c72d80ef029a014404582c71cae0b948d7842f088a110c72c8e6306ee0f2c9008cd885cb0b1c72b814d00a20a7c72d80ef011636a48378d2701ee39741cb812d2152009c21790cf10da08ac1138e0b1c4e1e4c12880b716c50b1e163814d00a20a7c72d80ef011608348378d271fae1d24096886d005e15b41b742cf88aa199422942c7829a014414f8e5b01de022c8d7844717ea48bc20d42c1a0de48dc693429fa0de349c72782971b5248dc854829f0886397438a8797089e39641c8842f028211a42778e610e221c0c0bc91df19090a7e0a682971b5204b40138e630342471c66c4297829a3d12145c26b121a245414f40f9844203e2142c1691a4d0a0e86a91e8815b1a5c056428187360e3c1ca8e5d1cb2395c21f900e84ff06c41a94239842613520efc1b1193a13d494541c385b605747f6418b8cee0ed209fc4cd0351046678c81c11c6a49f2088c3b31056022a03dcd891ce60bcc71e4079825a347202dccd505e632d200bc079002e01c41a08347064e016c33f86a50cb61af47f8873902663e9c5608de500361b1c154811909b640847e286e10dc6173c03d87af0642044208cc2a90232062c0ac807b0642070a03dc94700f6240208cc2a91646273403d81590315044603d87d516421d9c0fa909680f708ec93287d480b71b1c1a081df00f601e400b832704fe016c17c896c80b701ec1938347067e0d0400b807903be044413f89cf137a2b6c4d884cb02b63bf402d89cb02321b6c2f383f1047227343c3836522e504661a0807b064e) (ReplayFast.packedGroup 6 0x5240a38dad00ce053411a8e85089e47ac8e0802f1a5e43440588e88846b051c6d680351cd23a2c0a4804d072208d47c0871120de434c6974235828e36b40488e6900ce053410e822100fe394c74980fd01163a220a3c29700cd03f67268e8280cf019c7188067238237746d68189253a339203fce69043203f2033cddd03d610bc221844f1d163a140a3804d072241bc6978037046a323403f80670a6903f607e8e1080ff3a2c1c8804d1bba051c43082751bba3a2c4308e691a5e051c056807f043a41b4072871121a636b213ace691a5e00dc74588cd1d264a64110904e846b110c745844f1d0a37740f5827509e243247478ce502e608d213ace8b072237740a3842f0f4907ae06980cd15d6323206cc39b03d602a68688e8880ff33946ee8e69015a062424983d11b5a02a47198279020e4674745803500b208746ee814501b23d147ae808700fe3a141c884050e9a0fac43040a9820e46747458ddd015a023c0548035043a03647a28f5d1d0a2c6c202870110c202ac1288b63104e1fac7004225827a10d47418e93072600d402482251ca60a445d187a70ef21dd43c188a90a4a149c2a58e3304ea01b2148c0491d263a0c21a813d08c20e4c14887830f424a642354291844a394c1c980351152149429385450a8e38cc8278275a336032c6724225872600d406a821f0dea1bcc827876d0f062e8c2a288a881f339a43988c8d006a03bc05680d5043a03e47c08e93071a0e447418e8b02aa09d44a4822b1c6638445b190b081fb39a46078213043a08847198e5305223a4a037c13b0092086401c81cf02d205d46d68c8d01fa10e401086f51c661bfc112806e8873035c0658e8908634804672442382d206746d6440782da36b21b4d1f519c907ae1c883971d0a0d5c7414101820207ac7344101845203fc08091d9051e0a3446141eb85563a2c0a4839701e6009c01781c1045234bc18681eb0a1243ec1b440b18162434a202c04d07220c3a029c22900a50b3e1fd82ce838f0d5c88990e923aa14cc0e3881f09d501d61168074844b089402944018c060f9a1c2c3fb08b2117c237838480f3452c083807907090036024821906b2438c3998711001a2efa1fccc6918ae063c63a43f7881600ca0d9c32f076e132c0ad81b30c4e186c310862920350f5e26383d687df100c955801e8267194432e4077a382415409a81330c86109c212802f010e4122015c02b004e02cc03b43e38fb2280a1f0d0bd07624952097ccf120a204bc7f48d6887b71d4438f42a785960a9a1e2c4a30ca21f421bfc147209d007e00f837e8223007c08843c1803e3d5a1bac01f1acd0d6e00f85648653007c23b431f803e300a08dc01f0235048600f812083c7007c0f1430d803e340a131c01f04c50b7600f8e9c85af007c7df42b7803e30da155c01f17c50a9e00f85728543007c262424b803e092a14ec01f0b5d09fe00f8f9084f7007c7b54275803e48320fec01f05ad07a600f8274832b007c78f4125803e21ea045c01f1e1501de00f8eea80eb007c76c4071803e37ba02ac01f1bc9014e00f8d5680a3007c695404f803e0c7a022c01f08b900ce00f80328083007c045403f8ba60492011c329015d008609d827e803f2ecc01188b1003e013c028888500420fc49438c9e8043007c0108885009e0104029805102da05dc0bc88c31a460d1c63f8375015a351401f804f0082034402988c510920f7413c82ab190100fe05e83d910950086442804f00820154028802102da348c512803f04f601141798418807f125c4624021809e01441f88195193e0cf41fb401f8046014c02791a500e200fc00f8fa5119201dc4248887008207d40d38e44803f01d403891a500a6008400f804f1192010403b8199110e04a44608f89179e0d6c4244077910e4694464805300a235fc6b5834103ea212201fc02300e20154027804104f6011401f80bd06823ecc20c4075867e07f4038807700ea212c7aa884880eb01dc19f8071234a013c03a88db119202f41ec8ce680eb0cfc03a807100a6417a03bc33f03fa01d403891a500a6239c82f885480eb0cfc448807103fa21040278887017a2894673407180e2013c19a8423110d01c6193807103fa01d442b867f0dbe16a46f9883e80eb0c9c03881fd10aa21248d2884f00ea01dc34585490afe07a442541fd854e1f6c283407180e207f414e832b10810a76038832f03fb211419a888283d30f647644071864e469402a807500ee1f6c7a5862f0d0e19fc2bf8eef00e223b447588d111aa07f4477407180ea469403b83271e9619fc2bf82a70bde1ac43ed84eb047a1a1c02a804f00a60a74154807103d22274543889f113607f62a48c7c83d30c9c0278053053a0a9c2f786b10fb613ac11e8f4b0cfe0aa48d281e90656224a0f4c1fd0542176c0f442a1864218e4002883283fb223c13d82f5008907a63f0832b112101c646588c9119e226441485d106421f82011c02300e207a41fc8887066a21220f4c071004617cc02a804f00a201046bf8e9f1d320e3c0fe81e91a6507f60118e9f00aa3a641c7804f008203440288d7f00e217cc87187110f2a0f8a0f4c0d107c61e4437f819923d236c40b78c90808b013c020805500a20112038c02300aa013c0288041007e0694022cb351b0900fe74f83c51d31008e01184ad00aa013c01f40238046)) (q (ReplayFast.packedGroup 6 0x32ec19a896f214a0a5c6b540d786560cd44c140a98152035c1778d2c8153346c1a38d33004a02a414b8d0906160d1c4d58f69066a067c4c1828f1949035e1a38d32816344dc15a916481530d1c69989a71a0d01b60368d7e812b39b4750868f1d5101fe31b88de80df0c6c16d903c80db0bcc71c40678ade18c202bc3b3044d00ee01d8057004b00ec0128d7b00ce3394065819901f23232033d0c90076303c64680d701aa019a01dc05300da00ec6a9886100de33940128d7b0332101a01dc06f004a124c01d8e85074645b201dc06f00a63a2c0128d7b007634bc07a813700920e4437c80fb01de01fc74180531d1600946bd8435072200ec69780f5026e433c140855125823a4a037c0531d1604c4036805300de3a1404a8e8910c200946bd803b1a5e471c864808d191a03f403f894c812b014c74580251af643249008c8d07520ec4112406f80da014c0128d7b00de377404a886080df43248fa8c8d1b5a3fe474480251af600ec6978137016101b603680531d1600946bd803b1a5e03d409b8c0f1f72044c1cd8397073e0e443858e891d063a4c74287170bea071c71982f31cd101b60298e8b004a35ec01d8d2f01ea04dc024842f086a3a14089871100da4654080406d804a35ec01d8d2f01ea04dc08987150f2e014c74584351d0a10bc607806b08da1a2c7349299043a084c1d38e531c663ca41028b8d050e18ea029c0251af600ec69780f5026e014c037806d22c205ac6728283191901b60378053004a01b2037c0251af636b403781871bb901be6d68053004a35ec0cc905119c9014e0128d7b007634bc029806f1b5a06640cd8ce51d020d1c14c8e691c6631fc5c3406f80a605ac64680251af600ec69780f5026e0a0c1b4405380a63a240128493004a35ec01d8d2f1bba036c13b80f5026e012408987110e1a06443a587271d0206dc1498299015a38cc10888dd07ba0ac2036cfe90925014e1d780531b5a00940a38d7a80a746dc07280fa807702a40a180a900763a2407780251af605640ce819903363a446728e8102ee1ffc17b403b815200946bd81491b5a00ec070819919c900ee02981491b5a00ec0548175083a3234741809101ae0e548e882df0dfe02a40ba8c8d006a05440128d7b0092049c0cd86f51d0208341a38041015a0ecc62c4053815205dc745839b004a35ec09e81491b5a0f5405481510092354c0738c8d006a035c8e787010e0e3eac37b8789041a0f94020846908da10d42aa8e85074e3a4a01dc0a902d200946bd8dad030200946bd8dad007601b405480531d0a11340cc8ce501c21ffc82883031269014e012803b06e22eec03680a902ee401a01dc06d1d0600ec1d28e8506aa0ecc74983af1d1211d41c580a902d236b421780251af605d4646809123a21c040cc87770efa33941bd836716ea414415e8b4e807702a40b48dad00da3a0c01d842f004a35ec0248175191a067474880d9087239a403791cf0276384438086f700a608740564181833a3a42036c41d004a01b474880a9084635ea0a4c1690151050e0b48dac80db00946bd80a902d236b403681430752051e0cc8430828702a40bb8d5280db02a40b48dad01ce32340128d7b1d1610bc0cc819b19ca3a04054813101c205dc3ff8035004a35ec09e804908d20d1c3cb82f70d2e01fc036413187160e6c9008e8881f305ac6d640e782ea02a206cc397071a3a2c21f8e84815303640548c8d1d1e039c74581811bba13c401a80251af6012407c40e79d1e377401280e709e63a241d792010925039e646841d1d06060401a80251af63774024819109263a04072803d1d1202b41ca80e6812b039404a4101a01e3a0a07dc025092503e60c884931d02039401e8e89015a0e6c073c30f1cd103660128d7b1bba05bc04a40a99bba00946bd8171012b061c6d6405783d63772012c0251bba015c7489239031a1b0c6d64025a0de00947458d2f02860254744839b00ae3a4427480a9085e11a43d186ff01b236b40b591f5191a47a467240d99d1634bc0a1842f1d120e6c74884e908d21e8c38690d2812b41bc02b80ef015203ec1f44025829a303c0548445088e3a1414b8dad012a0ebc0778f2f041a40f408480ff083634bc7418c6f1cd205040128347246e02b41c6804d0e223e0407c80cf15d50096740834b1d0a0aac680802522c639a47498e3305de10ca04ac0571d2202a42228e851d120f0c1c78297009a111c2178c0f1e7241bc0848d2f006e03641a380ad01ba106c74183770ef639a404a814100d903667488e81034636b2054c14d026224fc6d680571d22009c8e381a119c9015e5d58056812b39a4109821d0442086403f8e331ca63a4c70881011d05015e60780d900ae323406580d701aa3394033ce890802394a02bc0d900ce015c742406780ce053486491eb19ca00bc06880a880af015c74180671cd2051c0ba8dad1a5e3a2c0a491a280af019c734814701b205e40ba8dad1a5e03dc74580571ca6486c38a87970192053460780951d12354c068921519ca3a4c1d68ca0812b03ac96440579a5e015c0328c6519ca02548e340d99d16019c11a8c8d02ea051c6d68d2f01ee39a40a480d91d0a01341c886f9043a086403f8e531c223a0c6268509050103660a38dad01ee019c0738e690292053486480d900b21be41068221199a3a4a11ace691d16) (ReplayFast.packedGroup 6 0x3eb42bb8353038604f481e8d99015a39fc72386791a8104f61359149121a0904954895705d63eb4098411f921a0cfc08f413187c629da08fc6e52065046e6c98df917c2064401e8ea480a3014408d84e1002e006208dc2cb00a2470415e801101010146239846f00a1046608c8b0f095e2c1a08cc4b709622ca2089c94b064504260af8165138a001a06ec0dd01aa3252080c237064212d40ad8f0f085a0c543da861f100e1b0207fc32d05a219dc2ca40fd86a2200207ccd9723523b3a079c0ed05ae03b400e8615236e18c2076c01d06a5039e07a911e803b0b2c164801d054e019c31840e58c6e329a017c3270031007604380e50d4a004416582c900ce007431881570ad20dbc017813481cb0b2c16480670c62047c15340db8c6e072206cc6b307dd035e2f583be8197194c33640a98bce42f204ec5b90d41006600c834a8133035415940758b8e046a037c6450131016e02d8cde80db05741a2406788f211ec020405f82c200ca012c16509bd00661a6801180be19a40088c7904d9004600c801114ad006600c805f0cd2036c77c81b900da019c0128011068e01d4054806f094628f4946809d02d235d204ec01901da0d1c46187ff244e0272037c0a900be3be460281b900da0064076834700de1d8c04e8edb0ffe489a054c05f1df200641a3817702da4114461863f013901d651f8321124501be75287631b262cf44524067837200640088347056a01bc03a81b900aa00641a39043214a43bc033815d02c240cc3f780330c7e192c2d3851d25660df422d40759f363c544e8895b065e39b403a8e39025a41bc10980f3223e34ca037c011058a032a00cc01900be09b40bb866280bf00444e9401980be0d1c00c90331dd218dc3258169037205b484980548033017c06b834720860094008806f244602a4483924f02ea05ac00c40a98152035e036815112ad02a600889db13c613043df82bd063a3e1c529815913b2128c378406f80be00440dc806d13c1017e02f8011068e01bc05482bd0197001452940a985f2347c03ac0ed1cda35fc71c813b04260bfc3ac870d20e234cc0b480c5118501be02f8025002203b41a389e300de05dc0b48075056a3bf44614075944201d44618ea51b621ffc8e484b902b6290a037c011004a017c1a382a900de0ad404ac36513a101be4f182571cda35fc6998d1301ea41c44ed89d112b6447c38984c10476084c3af8b9b060101b633483472086091c8148df305a640941718d6306ea498a02fcef900be01b414b80250d8e019c008834717261304037807586662742037c14d1cda3a9c00c80ff2382422c8f5842f1d4201bc0bb808b166101be75487410442086a00ccdb11cda34cc00c80f7223e45941098e3880bf0a5c0338011068e0ad48378ef900be278c250818304ca320c00c405f84a2017c03785ba80db0044036406f84ae017e7368ea51b6205dc0bc8d33192248dc95087110e06017a036cef913b5019e1a38066803334cc7368e13003236c2008c01120de05a4076834700da230c1479197198d01b66558cac802302a41a380d70022255c8218067004a39b46a28d7f195a26ac65d828f01623da46748e1302d6324492780cb0019019e14b806e802301d400881b900e20ae406b80a901da0d1c7368141012a019c5018ef91afe01b48388c530e26157c3af8ea904420c1a033ce6d182615bc32c806702160eac7b2806d0232148204ac0d7068e39b4012801105720ad403a86c7015206c40f7858d01b2384c0728a210d3213049198759102a1c34390923720e206a203ac011037201c415c80d7015203b41a38075012a0eac7b28e6d1d2a3a640a080e680eb06e400882b901ae02a40768347055601d466683a11d2a3a64073c1150e221dfc31240d98b1a280a008c6c701ae0d1c736803b0022035c054834701b2039c4f680f913ea3e6c78a905f150d03e60d886772466130440a872101f238e417981ad017a279a07cc2a903e244dc65d86d51c2600b40de8233207a07446bf90cd20e1036605481410022035c076834701b203e407e91371976384c01681bd043240f46bf90710e221c4c398875f03a20c1c1288117172503f60a08e3900da084c14b903d1b62009c91b80c10e2633a43af8307022e03ee05e8a0e81f33e6c78a8e3900da07d48548a31143a4a34057827281b3035c1a380e68023035c054834701b21b1c01d801101cf0be477c806c802305044c1834712da259441e81f303720b1402a89690716004417d811712de13547cd83df12ce3a7c2a4808b1d5100460f9832101ce384c10c86990eb21c343968011230d039e1c58969107a25940a0913704ca38e4648821306b20f7c0ed40d981ae0d1c73640d781da0d1c06b80d901ce00ec07c8297207a009c08480c1063638bc6d58cdf061609f44c140f9868e035c06c80e701f1036e33f80db1f4d03e662e8d7681cf32ec78a90431f361ef459d40d981ae0362072c2b51e262e4c7f2820f0c6e18fc06dc2ab0d39036606d8d7705ea38bc14781a519bd035e1a382f101ae0ad401d80db01b2255c821831d0686488c0b58a6d01c3357c12d8c6881b3035c06d82bd05e203647c48f130cbe18fc8228a03065627b44f789e9003621ca06cc0d7057a2abc00280d881b70a5c8548ef9063a3e2406cc339247d035e17782f1068e035c4ab90430f7e)))) (q (q (ReplayFast.packedGroup 6 0x144f240e5818e2a3c4c183370cee29f42ef821f15061d1440786e910221e0407e8461023203945428a2720562a0425083fd13ca19a40919087085618fc22991ec8233087c2a08561198a2a2a07ec0c7151e260c19b867714fa177c10f8a830e8a203c37481190ab603f208cc0c7151e260c19b867714fa177c10f8a830e8a203c37480e501fb2a145138a81224e2792072c5e50b861994956851f226e353c95a40c79506087c0728a8b018e0b7c07e8a81023207ac544411981ca2a2c06382df043e03f454083c50a82128c32880a91476249c6588ff520f903f653e80e51516031c16f84650976087c3288a3b025204646c780772152128407e83c91511046606382df147604a4072801b054a415454487c91b16129c6c984f31ab6040e4d48011169d031e0638a8b01cb03940798a88818f087c53e80c70b82249c2da8103151247fc14f80a901de4b02063c0c715022a0c10f84a30ca21aec402878d018e2a040818a89150612d410f84a30d0e3f3c4c187b320ae249c1ea88248207087c32880c715022a0c7bc8a7c818f4a5c54480c7094e47ca072c9e5058241ca063c5f30b4e031c4c18a7d0e3a0392063c103018e29f2081c5f30b4e2a4478180e4818f0ef413b80c70be60f9c4ca80e5017a12fc26b8cee81cb0b7c00d83e7132a03944c18a83096e3c4c54584651d7e123c51d80770252361a072c3e7132a0ef413b80c723e1013e0dd804e812336fc6cb819919f5013e027801880bf046459b84c3165d013e20e8151002247040ba817702d20244027831d214e133c26e82b100be11e4020841f0822048c072805704562b5448e8231023d039689086b501ca43ac7b0820b0b4208bc89781ec81230044193815101220d0408182b701e6366a15bc01b056e294a080c4a302010ade00d8ad7046a2b8c4cf80af1511040e048801b0d6205a40ba801102a2178436c82b708fa2d3c08142b780361ac40ba801101e6040e20f84110246040c157409182d20244159c4e10bc102461a2827702d205d400884cf09ba02b401d8e7d1b7e326412c809108510ac626e84cf02a211f49188cdb169e126c0918a00855f09ac5b1893a855b352c0d38cbc80d701ac3a484670011064673e8c990322365a14fc5e7053d0aae0a982b6854f1acc1fb801e812b1b1c04a42998d8e28d2148c6c717ed0a3e36387f685171b1c51042318d8e08c2023c6c7008d0a1e3638b9285071b1c43f42818d8e22ea13fc6c712d909f63638afc84f31b1c4f942758d8e29e2139c6c7160109c636389e084db1b1c51c42578d8e286211ec6c7123108de3638abe846b1b1c57c42338d8e268a113c6c715b508963638a56843f1b1c546421b8d8e22da108c6c715e100ce16d8032840b1acc204850483c7058c0f142018d66115c05b415d86be102c0ae41f58cd2048c2538d7502fd07ce6dd8ed3034233da0f5c4a3097619443378465070e4b2a022c669024601142154191827606420ebc04902760ab2026c04d009210ea081c1032372127a0dcc6750c6903665e881eb18b606e48428abd097e065406c893d0f72280a06cca8b0642280c52a81d715fe135c06c41eb8cd2280a0dcc6b317a20fec2b39093226a31cc8f9849d095a05640b28aff1406001452a8f0115ee2a2c18883131992115c4d040ef81de4a220d8c5e724aa02a42c581b90d8a06c20f4c3b30032005c16e81231055076e251815b096a0de43fe92cb0c3a187c847848683af0cb49168ef50f8106b635581ac83934b548a0820107010636014818d02a60c320e3c2651f4106360c680408383048c83183ed084906c61d880ef00810366343924501b106b6168832b07ea16441eb83f5256d01560a98054834b1d6418341a384ca08a40758fa08017002c86b419f802a1bca0cdc005140d064606a8259055d063616a81d68303383470c868f1c3905761de803282af0474020414d867e00620a4c58f02f9050e2dc83b70baa12c42fb83d9069225441e783cd09ee13ec10f80cf07260dfa09ec23d04e21674145407b80f6017c120816b02f205d43d68f6080f7017c03d8241038605ac059817902ea44847b0864b0c6e424c20b8c2d135101ee02f824100f605ac7b0411f9b22390c1798e7880f7192c16d82d9023e09fc31b805f0c7e05d48a686c70d1605ac18e80df245e1a7420a81e9045615c45bf8047027a02b413c807a827b381468c86d31c5501ee03d8ca2823f05e402f407b8b56337202fc353048209ac8a4814302aa04f417592a9121a017c0dd905280bf006419e890d04d6452409e82eb0286055402f814703760d6c12092a9242e070c09681b1023e03947b081590ae2126c529807b0d4641e477b84710fe62cba0a3c1650495050e1a9805f0482083c7b091fb02d205b45c5413d86a6017c8fc81692479043e10e82131c45017e08789570482017c31f8f5b1ec1043e120805f0c7e3d847ad824100be18fc7f2826b22920bac7b0811f06a60a5c8b080ad027a05942b88d3f021e365a09ec03b191238bc5c18cde826334fc6cb8e7d021f19e4722405f84824aa48a4826b121a26741758fad0aee017c09e906f021e3b546cc819d1b81043e7ad813c80bf0904954890d229209ac35a854102623eb429b82eb038219a491e8501021e0d7402f413184824aa48a4899d026104f612092a9229209ac486895705d6) (q (ReplayFast.packedGroup 6 0x2140968154825f0a3465d8127224200f46698011022a00b417c801d1406063c6af906f1e72345c70c81810c1612ac70b4127851a02c208ac0cd024e030c66940bf810600ec0088251057e0b1405f8309025e016409a8137028a033409c81771a2e0c8c3b7870f022905de8378155831e357a09cc03b00720864191876f0eb61cbc37b830703a20754858838b0d16153c0de85090b024b3472341378076334c191876f0e5e074485881bd259a335209ac03b1b860c8c3b7872f03a242c40de92cd1b9904be15a8176824f370c0698c7a82230c8c3b787710e5e1c0c85880ab1901043e634818718d902fe15a80b1802e0d12041c0b1191200446ec80bf0106030c66f81891b5646c473b80111bb202c4644803d19be05cc0668e7b09e205bc0048d2c816330040088dd9002e02c405f808317562c2c73b84f11cf6100466f8189250e36aa041cdd91cfa020c0cb810e8163004405880bf9aee376480e8187007a36aa058c03b002237640698127036e1c9c37f811104b6383411482510e4a1c243958035002e41bc08680bf12ae02c491190131c5e00a4016860519be04bc0cb8e7c825f04d46008f5d08921144738849f042a145c73f40bf868a18f494a827719be02fc0c481971b5639f40838f451eba209c20c4127886e41bc09c4111a18602ac6d5808f021f00f466f41038452071a07cc5b10b5216840c940dd817a04ba06ac1a91995027e04f80c0813319bc33e8a5480e741bc68a406187b208da02fc60d075241d202bcdd91bea0fcc6ff405398aa09f2027c4e70879003e00c805308f2015c00780530cfe013c0dd811100e6055402090fd0a26136c32d8319040a129c89d88be801f003c0298057215219fc02781bb0022072c087400f80a6015c079801b001e12b42f0805e80af014c345800f002202b402b804f09c216ac2f084cf1a7d015e00780f880a7003c0278011024e05e4253805309ba133c5d4405393520eac027812702f2313c06a81030022003c0aa91bb19b6015c57b83a5071632dc06e90a914a6018417e80ad00a602640f541278022003c0aa91bb19b6015c4d483a50756040c65b804f117e421c093900901ba42a45298a110c9228b2093c0d513520e941d581552376003c027801109c202b42f0821d099e34fc7638eb31a1a3aea07cc4e10bc2133c73e40dd86824024104405780360794253805681ab26a41d283ab009e42a46bb8e6f1ce22f0469640578036138c0f2400f809e00440aa816b02da24fc02b80d5135246ec66d810307160eac70488bf210e037416f8d770252294c093800e81bb274c50182fd1402003e64d850b015a037400740d58d16015c49f815502d606ec027801118fe02b402980f903d6035412c8191121a0d6c09b8d071aee351486e81a4826f243448a80ad00a607ac01a8c7f009207b46008d2d1c5e04dc5c18cdf1fe609dc846875317ca485c73f844b1ce907b612c80d51a260b9468d8b8305e632941828ff30eba09dc81641eb9902318463486791911064602781bb0222004402b8c7f0d1624fc48780670252247207cc0530022015c63f804f03760444345893f02d601cc1358b63121e025409480679a0e1d246bb405782da06ec07c83410322015c03381ff09c209ea02bc19101f20d040dd815500ae05b40b58073009e00444d483ab074a35d401d8b03202a0a4433480e51e3209ac273419181f206ec0aa805702da01cc0278223032226a465b83ab074a081c5819014832303e41a084cf09ba09dc49f816b00221a2c056819100a503e60dd815500ae01cc1a2820b00624714416820921fa32da039c1bb009e00440aa833d067e07ac1008057041644840b581ed00e60cf410081bb02aa015c105912102ca05ac89b833f002246ec08181e5055d01ce10581bd08c21a2c033820d00e6392c3a48d2480e744dc56a80f91a7e01cc70d420b8406082c65b86811a99080619f81eb2152013c00881ed021f04c408741ed867e1382087ce4b1a4a35c4711810f170d07ae2568147099d04460aa81111951079626e84cf0935078e2ad83cb226e481a0ebc24504920a9a0e4c28d1e5a44841a241a999e613d4678419984263dfa0c2c287022e025203ac7a9206e0794898856b06d6090c03a826282ef3bf4864826a82eb1da439087b50eca1e74611916f09e2057609484bb0351054610981d6823f199435c40b79fda3d840c1824d016d04662518a4a81fb42ec78a92d681cb031c51d40b5816a30ba063c0c7151e29f4541821f01ca2a144f281230f72249c2e08b271502129c1ff84a702463014843830d05aa078a072c9e5043e16f428480e5150e29f40638a8f0cd22a0c25e8b271f0a2a04408880f0f021ba481584a10246449c1fe909318e6118406580d909c1039607280c7151e19dc07e8a8913ca2a0c10f81510b862a1432a859f14fa047c49385c1018e2a3c2ef84bd164e1b345408811101e1e0437486bb0942449c7dd91cb08c213840af8163023207220a8c21f14fa047c49385c1057a17b40638a8f1fa22a2c3288a8314562c9c408880f15021e0437486bb0942449c091846116be04643088f31236e061208fc2bd0cd2171c95c9023120a3f440158a85039e2a2c54180c7151e087c2de8655211a02d45158b271026203c54087c70dd20804288902b02ba0a741b184a1084103960728a8901fb) (ReplayFast.packedGroup 6 0x345401c80431ab603d488f8d49051a32ec0148ce2807300440048017010602fc00e806500d2000463a80e900ba370c01c8bcb1bea015c1cd83911be237ac86c80f90bfe3c82021c0830022002400b80bf003a0194034800118ea03a41c58bcb029e01c402080eb045a37c41ce8dfe807f00fc0088009002e020c05f801d00ca01a40008c7502de030c64f403f8022002400b8083017e00740328069000231d4074805d0716370c01c91c1029601041168dff00ae0e4c2228dea8003370c10c803b04b600043ac8307026a0c242c98184803b0044004801d05c60b8416a92cd007e41bc6a4403f8022002400e82e305aa4b346e6804b05c2020c6e18219007600e405f891d023a096c63a80e9007e08b404580411be242fc1d98ccb1bea03447f0403f8012004405f82e305a60b846e1891d05aa4b346e691330106086400b83271bfe2d8401f82ff20de35b201fc1bf0eae1d6437e872d03f607dc2df85dd148209d40218a7a803b020c01d8011001202fc00b8327055200fc11e891b120e04d433b8309030a280c00e89170b720ba42a08631002e00441a282bb05720a3419490551a9100fe04180110012370c10c803b0072005c12d825d04a631d401f82830186332c0338309067a0c9413f876f01761bdc0a0807280cf09b41388677064e0aa494a834504f20a64146828f0ba60ba46a487e50a8206843188bab1bf900fe01f803b064200440048dc304b631d412e8bcb017e005c0618ccb01a237c409b82a9050e025494a89ef0ba6104c19d403f80760c8400880091b86096c63a825d0106086401c80bf002e0c9c1548067050e02544318677007e4a541a289ef051a0ba46a4854120de121402b4067802200246e1803b04b631d40418219002e0c9c154833d01860164665803f032a019c07d896e80cf00ec6e182530432096c63a803f04ba00e4033806d0df63bb4039c0731ad901b66fc8dc300722f1c4af84cd0f82205439086770daa3b940a88483027d019e07089d8807f05cc0bd8da316d23452004c0bf010600ec00b8327028a045401c821902aa026c060808d02b200f401f81650612019c02c825b001235e437b876f064a01b450d84a309aa31840b98d3c80db020c01d8115017e055404d808d007e0c240a28219007a0164193801702b2059403380091af2030426084d509be34fa033c23d1236241c19189110cee1cd486091c2801302fc08a81550136023401f833d0612020c01d81650432051400b83270552094c004832504e209fc13682570ede1cd47b38677099a1d6c397872710221b5418381b70f02074c23386530a9e1a4201fc03d0106005c193801105524a541a282b9051a00fa004c1150076097404680c10106026c0aa8219017e005c193833d02ca019c03686710012286c511865108ce128c25a86bb0dba201c1ce8f7280db19444f189d91efe19ac1da4067802e01b401e8083028a00445018307003a1d64042870d025a154c8388066801302340b28009021d023600b81c9011900263288671067a1ad408a803b04ba096c060808302aa051405f8017064e004426683b517e21f0400481b70942203c6308d3f0e4a05fc7af80c30f06056403683b90aa604dc7188f5d1a7210bc63b91cd1a6d043e19e803b022a094c04d82a901c3258c2d28a08818300ec08a809b017e004483780c1011a00f40b7859907f2096c90189070e5e016c38091e8818341bc041803b002e00441468cbb03920d140de803d02de0c241fc825b06463bfc0e8409b85c60b4c00b92a3068a0b840aa8115010600ec0088293013601c4837816f0716016410c8039028a1bd400083f8807f016410c803b0072051414380950cee03046bc86f7192613043b78185064609e44f7825d17e213cc01f40c180b2056406081d90b322eac0838e411eba0e4471d40c1807602541438677028a0bb406081b7246613044078ef3021e2b9c18b89170b120382087c03b027227bc12e80e187ba00fa060c28704321c9c394872d0eb6074c1839125030a27ba046c155010600ec08a80bf002e0c9c008808d057a0cf414980590136220464f906f02fa05fc25080c1071601c40a7828b21fe043c5c440c1850e086401c81451af21bdc64986ad09821dbc0c2825d17e20c9204dc2930022163c170408d818200440a4808d017e338a046c115002e0d14184815500220234070811101d2026a088c011022a055400b83450612023407080270182327c35a8155017e004483781371e7234245c480088137020c08a801102aa005c1a28309011a038404d824d1ec218dc01380c100b21ad405f8c9f026e04b479c8087010a18ec8729225073235e4087c18901a9038601d817d022241bc12d810e8183005c1a2830902aa00ec08a801101c6030c060808d0222096c636817d030e41bc07041559a42004420780bf157203345c08017025e04de19e80eb81d627ac87f412fa52a482c0138097193e049e413812c80031cb437f825b000202aa08ac0830022049c703804b02aa0af4149811519a6063c09b8d5f010e052c0a78d17025e386401b81071c62065c1f98e1b1c3a11447ae89391e7e1e2a0aacefd19a605540088115024e381c0258083028a41bc68b812f0f0e38640bbc06b047104be0978cd2826f063c6af8f45025f06246d24127817e0a3465d802d024e448401e8cd3025e))) (q (q (ReplayFast.packedGroup 6 0x240088017068a05942b88dfc80070044041800118e201640058013028a03340c48197000600840138213110200240ec40219b6e3b3c004c017004a0d12001c0070012000c8378d3a8013020c003800118e2084c8378d1a8007002c0cb8189019a020c0a2800700b2004c00b80091a1234fc08380b112ae38c47ae842f1a6e0e4401081b71f6a1cac00180bd1071008627892871a79007635a86b317962fac0a280cd0312065c1098baf188a041c0b391b1012e30ec5b78027006a2e448e08171089e30fc61284f1174d004e00580590002001c638808300220ad4837801500fa004c5e58beb172230ec0668176802b053c79c8ef10041004e0008229056a001c837810d0a120af413b800b18e2020c00880131a2a346c69d8189032e084c6848d3f1e8a38c42278451010e10bc69b893907223cfc2bf8d410a4e1a3c00a87d30ab1004e008800720de020c03e800b057a0ad414a8289003a0004114810d067a09dc02c8c71006e004c6fa8e410312065c1098db71d9e3d14718844f08a2021c2178eb912723cfc2bf8ed10726067a009c03720de01f402c83f30026009c109888103b2391c71884510a2a145c2d6402780d61352009c03700fa373402b82130a32004c6f3401d819a03442078df12416009c093400b8002001c63882290106005c0088ccb1702002c66a8145042600a419e906f021a32940168cf3003a103c0978ab8805b19940854029810600040038c7119aa084c0088ccb028a002c5c08229002e00a48378345021a32944ab9223003a00b479c8cf28053103c0d18ab8804300b4911401d806e01641f98cfd0a3233ac009c39709a9002e04180111996051402c8007000208a412882b5058609942078c57226e3354109800b19da350c679906f194a01ac1ac400b8106000415a913719aa084c1328c570022103c1628251199605140048ca521ba1d6402c8359060e0e4c1c6868b19fa437c6754009a0de001e00082290106004400e8251056a0b0c1328267005200240c7800b04de001c20783f903f244dc1108035009235b42cc805b01ce154c0098ced004233cc1cf92828043054c7b24013806a307c39b87012501002e5c0803d11b1001e0148009031e004400e82c3056a0204000826704ca0b1412880831ada005c137840f193e0fe489b859900b6084c0738553007e001c6798ced042600d40248391086a008437b800a8013004400e82c3056a0204014800104ce09941628251010635b411480171796002463a826f006a103c64f8ccb011e02ac38087770e1e1c6c8388d15007237fc01f8df5008204ac00980071bd60e4458d837b042614947e38dcc800f17c413082670b36001c0524041979610bc7fb83a7058e3ca42cd403f8766015201cc0490442335c6ca8df1055637d2014c0111ab6000400e826518d2034c1288267173e0ad41378cb5011e02ac38287730076005c1a28309064500760148efd010601040218d6b0426012c0088d5b003a31a406980351ada32d401f8029002e0d1400883f10082356c00e8c6901a600a40418d6d000208a403286ff0e4e06dc0318051193a00e427983dd05960172028c0f100a1018e6c7806303bd01960208cb5003a47a46344063a40a0e7c6cc405d869e364a028c22900721f246c54043800200a489b40418052000489b80830082084c00885990106010410980290442391c5f580010452038c166829b0c02140a020c0410022020c00080511c02010c17981870b3200f46d340438106000402881ef008200a4114818f00ba010c166405d8022032407180f11efe327c0328c9c80a301040248029003a00440418d6d000208a4028808513d60b3459680c901e20174073818f07f2327c64e8553006a018c0db806589e6085a031cd6d0e521cac66b91e703f21464675405d85e644dc2cc40518052004404180010596010c1799137018a1662021c041009200a400e8011010635b40738043081e3dfc0c783f90aa600d402886fb19e603541cf920503f1010e16580c4808300a400e8011010635b400080091dfa004400080830082084c89b8dcc8083004463a8035081e01046f88ccb011e012404180e71a2a010c1cd83951bea10746f34043806a3eda020c049000208a4041801101e248141668dff0442039c68a80511bea3f9c1cf8f3480530af41f38011003a0a4c2078059051a0aec0418d6d000208a40148cb518d235ac6c58035042600e401fc6f50dfe47a201cc38b07360e741ca80411b1e07e46c181530a323142014c011003a0a4c2078059051a0cf415e82bb010635b40008229007600a40048c751b9a332c04a803500c6084c83886fb1a2a0e2c0ab402980b2063c62b805b19aa33c401a8a5304261bec1ee8f7e803b00e400e80010106040c06f8029007e44dc02d80431042068a021c0cd031e01640088d6d1ad6362c109804309e60f1c6c940439b1644fc28485f3036e146c3948d830f0a14646cc839d0aae14c45b2403f81be0004081801d010600a401f8173012e482c0088ab9227e3f1c08d8c9d0b3213cc0cc403f8022327a014d2630052389200ec0110002356c004803901be09a400081030106004400e403981d200441498d0f193d007668a8c4d01ea447c11082131bfe37342ad8fc6801331c46a440018106005c00880bf0012370c10c801d00ca01a40008c75007e) (ReplayFast.packedGroup 6 0x26c02f836b002e0492007c4bd15790036365800d0522267421e400d804e10f2005c06125dd001e001800517d90006010801900020cf40058007015a00ec007829722c205ac0b480a5004a33ec73e8c991b2e34fc70d80cf001900960078165029a15c2007c0190076000405680070016003c012833d029a092c017803501be00dc12a8e1b1b4a06846694037805e002c01d8309006e36fc73e8d3f028203dc0894037801605341258570806b000405687bb175215744ac402f801606ec1258019067a053483780c50ae20242003c99d0032001c0b4912120de002c0078025000234140f38089006a017401740358032001c0b49121001e00940f380891a0a06ec0008034800f002c0a38019029a002c000800702da05e42b88ba8800f006400080ad067a053400391370016003c01281bb007600dc0c180b701be0b6c0f9903d008e04c45a9819d055900de14b816b026207ac12c84b280170534005400f806e00e40dd8019029a1a940078043041e0102021c1b92152024201cc6a5029a138201bc16902da1a9432d800f23f6109a018d05711724242016c4c702b60fd433782d1035a04a4195836d0e9e1e6c12f401fa3c23a6a008c15b02ea024a001c0190682002400186d90d0a1a1c33f863f094e09ec7dd85b100b6019c04a81cd23ae46848dd82848007000c35883fd0cca127c00884a707fa0a8416a812323920ffc09240118d62018c1fe80030cca127c01c803f0212472c0188011225a002400a80372586327a008c4a70006135c0829245003e00b2001c0210022129c03184d7007e003c21283fd0086472c2cf83bb1a6a000a021c06309ae12540b280430022129c007842507fa06ec024836121b50126041803b009e2792008c011004100d61f480348063167c1378030802305a48e580110b3e01240dd808b2582016a021c3fd0542472c1fe803f1e061ac4150804309d600f403640438d620ff4334849f05aa028c2808057049e0024043401f87fa1a1401f86b100e200e402180970cca01a424f836b00b21ea4037801f0542075c28680a1014d0166021868500b2023a019c0330d75010619e809e806320bc033402f893625c40ce8cb8804b00bc91e927502c2009418f402f829a00bc1e0808109be1ad4120808d0082031403280b3001201ec04e80a900d605cc31b863f006201fc206835719161d52054c2cf024102061e08241005e0234020800903863ce426f807b0101010601e8041067a4a9a017c43d1406053401780a90b72280c0a68165032a092c25084ad17e2281a054cd2919a21ff476f8875140d029612a825915aa202c0d38c62813b41bc1c4409b87fa449c2f091cb05661104150406da24e129c0918027001e2d0202fc66907fa129c09180d92126138463940278cd20014843806d0c7e1a94013400380be000a04bc1e30005025607e8002811f047c001408d816a000a045c29f000501d603a8002810f06c4001408581de000a041c825000501f6079800280f30f8400140738152000a038c3cb000501b6076800280d71a5400140699986000a00ac0150005019e5ec800280cb30bc00140639e56000a02ec5f31fad016e96b800280b3078400140579f9e000a02ac6cf0005014629d80028097115c00140499e6e000a021c55b000501062f48002807f179c001403d8b8e000a01cc5c3000500de3078002806b185400140338ca2280a018c2d9006500a6864813c804f003c34f40178062063200ac00919e9004e0a28f58801b04ec00640038076280411a8a53004e1ee404e8ae3002a0cac0098003046a128c0578017046a40ac35d89c11e2604ca013c015046a0c8449d401d944e005e3fe8f6f1e0e418200ac013029a0392009cafb15c6000c2668a532132203c37482350672188c51380e515da280476e80130266062a009c7b90051000e00b8003004e2a9401b8b2f14a6004c57b823515ae007458a84a707fa19443b08955143e1ee43348123209a07d45a1909308c205646158d61002a035c5a34027806e00d400e8026806b005c56b8013046a129c00183fd15ee194401b8a5305be031c55d84650ec224ec50087b90cd2048c0fa8aed212605646158d61002a035c57a4017800600d4009c0130007000c56b4013802e294c56b8f130032000433f86b3006e02b401c89b5135a214c428865b063239447f881290eaa26ec06d800f1aee31fc6a48145036a004c3a683731b0900e600b8a5315ae3c4c33f86b3006e00e4583865b063243f472880bd0eaa036c02d81e9038900e600b8019000202b45298ad71e2619fc35980370252196c18c90fd1ca21d5406d81e9038a2d4a00bc017018e294a00bcafb14a62b5c01b82b302b247bc56b80371402005c4cf403795ae0f0420180370d06196c238869b094e2e2c2ba906f07a500de11f803595ee0b9c57d402d89ae1a1c1c2878700f1007625d801c805341a411a4027897e2c1a012c169004300241a9401d89a22c5200bc24707fa129c091849920ba058c0fe84e119c10056195812917ce306405c81f1035e0f6c3754013894e0e0c6b081230409002e1e084de8013000400c400792ae0d12001c19502ca0d3c12540019a4200040038c710106005c00880590016004c00e8003068a0054085878704c242aa001c011000e00040098017000641bc1a2895700124484667817c8013)) (q (ReplayFast.packedGroup 5 0x4139814d01ca001411282d10006089c977828104363e2411b8233006206ac1ea801504210016006800104e6053407282250656001416f801b0012089c003800b046608dc8f080dc801700340008273000e4bbc789834104fa119400f4009801a0004139814d01ca0cac9778011005a08ec13e8f1304650016006800104e60534072822505a200340008273029a03949778f89046608dc00591e1017a12fc0188227202e135c0ee400180020034002819b001a003c006801709422bfc328801315ba00240728a590ec22504503803d07fa194400686b30cd2026c3dc8123204605640af8af308560a742de8363009626943ea87670f8e35542884017801a2bfc328801315ba1acc00480e514b21d844a0803d140e026c3dc902302b2057c579829d2056012c3fe86671349004e0068ae901ca003450381011282128c52c87b9003a2bca007c027140d001600080e5001e056c00b82df098e0fd4002807d0132006408084a322d21ec43ce804d0026295448e83c50a8201ca009c4c7000203940ad84a322d21edc39187b10f3a1d44080800905a20cac016815d1846427c05688b308c6004a00ccae5005a2932002c2df0bb216e4263815b0946076c8b487b5000a201c4af8f130065005e072800f002e006408081db000a242c4af85ef06820ad401482a2803316e47c4899b03662ada00bc687001e039402b8017156e29344cd80bd036614a456f809715c1005e01f80e5001e0064080891d004623ea007c00f01ca005c01f807d15b2292c328876112660066041807300f202141f44017800a27ea007c003000e129c8f0823f05be001403b8d8b0252274a006c001001e039400b800d13f6045c50184a713fa1b2c35282df09c201dc30b400d801e003426489f6801b005c0728f99102a1bb440786e91ebe204c3d5878d001a003c23f81171406219443489fd1a52289c4ff89f7156a050c02a82de802f274c007c027001a003c52680e514aa19ac32880170c9a0c842e08b57148d005e002800f14aa293400b87f11dbe008200bc00d001e2954328866b149a1b2c00b85410d2211843dc81c1224e293c1b181190901005e004803d0056408c0078a55001a29343d48a4f002e24140e78019004328ac52340199026203c3e386e91f2e40ac1b184a10089005e006800f0f52293c2de8009007a00ac8118a550ca219ac52680e512e64a94198880f076a1ba432b902b0942048c89380450fda1184229820301960144528400f81ca045c1968677001a1b2c013800515ca002400b80ff064224f403a8aef0caa16f4007852c802f009c57281230cd21284029912707fa0364152842b2126) (ReplayFast.packedGroup 0 0x40068273000a000c1138225000e002416f4007801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25766 : (runProg 6 (evenMask 217) (s25766,get4 s25766 0) p25766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h38 h64 h78 h91 h92 h94 h96 h102 h103 h106 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25766 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z956,(R (R (R Z5359 u26 26) u38 38) u102 102),Z956,Z956⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R (R Z6532 u64 64) u92 92) u128 128),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2892,(R Z7491 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z169 68),(R Z4310 u26 26),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1153,(R (R Z5524 u38 38) u102 102),Z1153,Z1153⟩,⟨Z2302,(R (R Z6817 u64 64) u128 128),Z2302,Z2302⟩,⟨(R u121 Z3027 121),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z418 65),Z5069,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1417 u26 26) u32 32),(R (R Z5707 u38 38) u102 102),(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7041,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3375⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5220 u91 91),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1805,(R (R Z6100 u64 64) u128 128),Z1805,Z1805⟩,⟨Z2718,Z7269,Z2718,Z2718⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4128 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R (R Z5401 u26 26) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2180 106),(R (R Z6649 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2920 57),Z7572,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4472 u38 38) u102 102) u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1178,Z5563,Z1178,Z1178⟩,⟨Z2348,Z6895,Z2348,Z2348⟩,⟨(R Z3102 u92 92),(R (R Z7790 u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u106 Z482 106),(R Z5094 u91 91),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1509,(R Z5745 u103 103),Z1509,Z1509⟩,⟨Z2610,Z7113,Z2610,Z2610⟩,Z3465⟩,⟨⟨(R u15 Z720 15),(R (R Z5255 u38 38) u102 102),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u68 Z1848 68),Z6234,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),Z7305,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4196 u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5428 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2221,Z6702,Z2221,Z2221⟩,⟨(R u121 Z2939 121),(R (R Z7626 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4520 u103 103),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1221,(R (R (R Z5662 u38 38) u102 102) u103 103),Z1221,Z1221⟩,⟨(R u15 Z2411 15),(R Z6936 u94 94),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3183,Z7835,Z3183,Z3183⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z5137 u38 38) u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1588 96),(R Z5838 u112 112),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2666,(R (R Z7172 u64 64) u128 128),Z2666,Z2666⟩,Z3540⟩,⟨⟨(R u65 Z840 65),Z5299,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1981,Z6334,Z1981,Z1981⟩,⟨(R u53 Z2762 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4258 u26 26),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1103,(R (R Z5461 u91 91) u103 103),Z1103,Z1103⟩,⟨Z2242,(R (R Z6747 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7684 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4676,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1335 u92 92) u94 94),(R (R (R Z5688 u38 38) u102 102) u112 112),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R Z6995 u94 94),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u78 Z633 78),(R (R Z5197 u26 26) u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1706,Z6002,Z1706,Z1706⟩,⟨Z2697,(R Z7217 u94 94),Z2697,Z2697⟩,Z3589⟩,⟨⟨Z903,(R (R Z5325 u26 26) u91 91),Z903,Z903⟩,⟨(R Z2052 u38 38),(R Z6406 u92 92),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u53 Z2821 53),(R (R Z7460 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3879,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z968 u91 91),(R (R Z5365 u26 26) u103 103),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u121 Z2126 121),(R Z6558 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2901,Z7509,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z173 68),(R Z4336 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1157,(R (R Z5528 u38 38) u102 102),Z1157,Z1157⟩,⟨Z2319,(R (R (R Z6838 u64 64) u92 92) u128 128),Z2319,Z2319⟩,⟨(R u121 Z3039 121),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5074 u26 26),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R Z5723 u103 103),Z1447,Z1447⟩,⟨Z2560,(R (R Z7067 u64 64) u128 128),Z2560,Z2560⟩,Z3382⟩,⟨⟨(R u15 Z707 15),Z5227,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1816 u103 103),Z6142,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2725 53),Z7280,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4148 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R Z5405 u26 26),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2186 106),Z6658,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2927 57),(R Z7582 u92 92),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z228,(R (R (R Z4488 u38 38) u102 102) u112 112),Z228,Z228⟩,⟨Z1182,Z5573,Z1182,Z1182⟩,⟨(R u78 Z2384 78),(R Z6907 u94 94),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7796 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z512 15),Z5106,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1564,Z5792,Z1564,Z1564⟩,⟨Z2634,(R Z7122 u92 92),Z2634,Z2634⟩,Z3471⟩,⟨⟨(R u15 Z728 15),(R Z5260 u103 103),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u68 Z1857 68),Z6270,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4212 u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z5445 u38 38) u91 91) u102 102),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2228,Z6716,Z2228,Z2228⟩,⟨(R u121 Z2943 121),(R Z7637 u92 92),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z334,(R Z4536 u103 103),Z334,Z334⟩,⟨(R u96 Z1226 96),(R (R Z5675 u38 38) u102 102),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2415,Z6944,Z2415,Z2415⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7842 u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z5158 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z5845 u112 112),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2671,Z7186,Z2671,Z2671⟩,Z3547⟩,⟨⟨(R u65 Z851 65),Z5304,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1990,(R (R Z6346 u64 64) u128 128),Z1990,Z1990⟩,⟨(R u117 Z2784 117),Z7417,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4267 u26 26) u38 38) u102 102),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1118,(R Z5485 u91 91),Z1118,Z1118⟩,⟨(R Z2264 u42 42),(R (R Z6763 u64 64) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R (R (R Z7696 u64 64) u92 92) u94 94) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4700,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1339 u94 94),(R (R (R Z5692 u38 38) u102 102) u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2459,(R (R Z7008 u64 64) u128 128),Z2459,Z2459⟩,Z3331⟩,⟨⟨(R u78 Z679 78),(R Z5204 u26 26),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1738 u38 38) u42 42),Z6018,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2703,Z7222,Z2703,Z2703⟩,Z3595⟩,⟨⟨Z913,(R Z5331 u26 26),Z913,Z913⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R Z6446 u64 64) u128 128),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u117 Z2836 117),Z7468,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R Z5386 u26 26),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z2166 106),(R (R Z6598 u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2908,(R (R (R Z7530 u64 64) u94 94) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z180 1),(R Z4356 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1162,(R (R Z5535 u103 103) u112 112),Z1162,Z1162⟩,⟨Z2325,(R (R Z6855 u64 64) u128 128),Z2325,Z2325⟩,⟨(R Z3073 u64 64),(R (R (R Z7767 u64 64) u94 94) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z436,(R Z5080 u26 26),Z436,Z436⟩,⟨Z1470,(R Z5730 u103 103),Z1470,Z1470⟩,⟨Z2585,Z7076,Z2585,Z2585⟩,Z3417⟩,⟨⟨(R u15 Z711 15),Z5232,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1827 4),(R (R Z6168 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2731 53),Z7287,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4172,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z5410 u26 26),Z1023,Z1023⟩,⟨Z2191,(R (R Z6670 u64 64) u128 128),Z2191,Z2191⟩,⟨(R u121 Z2931 121),(R Z7588 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R (R Z4500 u38 38) u102 102),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R Z1207 u32 32),Z5584,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2403,Z6914,Z2403,Z2403⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7810,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z5129 u38 38) u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1568,(R Z5801 u112 112),Z1568,Z1568⟩,⟨Z2646,Z7139,Z2646,Z2646⟩,Z3493⟩,⟨⟨Z758,(R Z5266 u103 103),Z758,Z758⟩,⟨(R u68 Z1863 68),Z6294,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2751 117),(R (R Z7369 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4237,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1076,(R (R (R Z5449 u38 38) u91 91) u102 102),Z1076,Z1076⟩,⟨Z2234,(R Z6720 u92 92),Z2234,Z2234⟩,⟨(R u57 Z2947 57),(R Z7649 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4548 u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),(R (R Z5679 u38 38) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u15 Z2419 15),(R Z6949 u94 94),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3234 u64 64),(R (R Z7848 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z5172 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z5962,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2681,Z7194,Z2681,Z2681⟩,Z3575⟩,⟨⟨(R Z885 u26 26),(R (R Z5313 u26 26) u91 91),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2002,(R Z6358 u92 92),Z2002,Z2002⟩,⟨(R u53 Z2807 53),(R Z7436 u92 92),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4283 u26 26),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1126 u94 94),(R Z5496 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u106 Z2271 106),(R Z6782 u92 92),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3003 57),(R (R (R Z7717 u64 64) u92 92) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4727,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1347,(R (R Z5696 u38 38) u102 102),Z1347,Z1347⟩,⟨Z2467,(R (R Z7026 u64 64) u128 128),Z2467,Z2467⟩,Z3341⟩,⟨⟨(R u78 Z685 78),(R Z5208 u91 91),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1765,Z6034,Z1765,Z1765⟩,⟨Z2707,Z7235,Z2707,Z2707⟩,Z3602⟩,⟨⟨Z917,(R Z5337 u26 26),Z917,Z917⟩,⟨(R (R Z2082 u102 102) u112 112),Z6486,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R Z2857 u103 103),(R (R Z7478 u64 64) u128 128),(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3914 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R Z5395 u26 26),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2175 106),Z6634,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2914 57),(R (R Z7560 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4380 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1172,Z5555,Z1172,Z1172⟩,⟨Z2344,(R (R Z6882 u64 64) u128 128),Z2344,Z2344⟩,⟨Z3092,(R (R Z7781 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z5086 u26 26),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R Z1495 u94 94),(R (R Z5737 u103 103) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2602,Z7104,Z2602,Z2602⟩,Z3424⟩,⟨⟨(R u15 Z716 15),(R (R Z5250 u38 38) u102 102),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1834 4),Z6210,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),(R (R Z7292 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4189 u26 26),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1033 53),(R Z5417 u26 26),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2212,(R (R Z6686 u64 64) u128 128),Z2212,Z2212⟩,⟨(R u121 Z2935 121),(R (R Z7604 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z281,(R (R Z4506 u38 38) u102 102),Z281,Z281⟩,⟨(R u96 Z1213 96),(R (R (R Z5657 u38 38) u102 102) u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2407,Z6926,Z2407,Z2407⟩,⟨Z3178,(R (R Z7826 u64 64) u128 128),Z3178,Z3178⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5133 u38 38) u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u15 Z1572 15),(R Z5821 u112 112),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2661,(R (R Z7162 u64 64) u128 128),Z2661,Z2661⟩,Z3534⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5290,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u53 Z1888 53),Z6318,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2755 53),Z7392,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3746⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4248,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1090,(R (R (R Z5453 u38 38) u91 91) u102 102),Z1090,Z1090⟩,⟨Z2238,Z6733,Z2238,Z2238⟩,⟨(R u121 Z2974 121),(R (R Z7672 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4652 u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),(R (R Z5684 u38 38) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2448 u103 103) u112 112),(R (R Z6981 u64 64) u128 128),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3256⟩,⟨⟨Z599,(R Z5177 u112 112),Z599,Z599⟩,⟨(R u65 Z1692 65),Z5982,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2690,Z7200,Z2690,Z2690⟩,Z3582⟩,⟨⟨Z895,(R (R Z5319 u26 26) u91 91),Z895,Z895⟩,⟨Z2038,Z6382,Z2038,Z2038⟩,⟨(R u53 Z2817 53),(R (R (R Z7443 u64 64) u92 92) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4296 u26 26),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1135,(R Z5506 u91 91),Z1135,Z1135⟩,⟨(R u106 Z2282 106),Z6803,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3013 57),(R Z7727 u92 92),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z395 1),Z5059,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1367,(R (R Z5703 u38 38) u102 102),Z1367,Z1367⟩,⟨(R Z2477 u64 64),Z7034,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3355⟩,⟨⟨(R u78 Z693 78),(R Z5214 u91 91),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1788,Z6074,Z1788,Z1788⟩,⟨Z2714,(R Z7254 u94 94),Z2714,Z2714⟩,Z3632⟩,⟨⟨Z940,(R (R (R Z5354 u26 26) u38 38) u102 102),Z940,Z940⟩,⟨(R u57 Z2102 57),(R Z6510 u92 92),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2881 u64 64),(R (R Z7485 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z964 u91 91),(R (R (R Z5360 u26 26) u38 38) u102 102),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u121 Z2121 121),(R Z6542 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2895,Z7492,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z170 68),(R Z4316 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1154,(R (R (R Z5525 u38 38) u102 102) u112 112),Z1154,Z1154⟩,⟨Z2304,Z6826,Z2304,Z2304⟩,⟨(R u121 Z3028 121),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z421 65),Z5070,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1418 u26 26),(R Z5717 u103 103),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7042 u92 92),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3376⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5223 u38 38) u102 102),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1813 u103 103),Z6110,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2721 53),(R (R Z7271 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4132 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R (R Z5402 u26 26) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2183 106),(R (R Z6650 u64 64) u128 128),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2921 57),Z7575,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4480 u38 38) u102 102),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1179,Z5564,Z1179,Z1179⟩,⟨Z2351,Z6898,Z2351,Z2351⟩,⟨(R (R Z3103 u92 92) u128 128),Z7791,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R (R Z5095 u91 91) u112 112),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),(R Z5748 u103 103),(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨Z2611,Z7114,Z2611,Z2611⟩,Z3467⟩,⟨⟨(R u15 Z721 15),(R (R Z5256 u38 38) u102 102),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u68 Z1851 68),(R Z6250 u92 92),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4197,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5429 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2222,(R (R Z6706 u64 64) u128 128),Z2222,Z2222⟩,⟨(R u121 Z2940 121),Z7627,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4524 u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1222 96),(R (R Z5672 u38 38) u102 102),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2412,Z6940,Z2412,Z2412⟩,⟨(R Z3205 u128 128),(R (R Z7836 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R Z5140 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1594,(R Z5839 u112 112),Z1594,Z1594⟩,⟨Z2667,Z7173,Z2667,Z2667⟩,Z3542⟩,⟨⟨(R u65 Z843 65),Z5300,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1982,Z6338,Z1982,Z1982⟩,⟨(R u117 Z2780 117),(R (R Z7410 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4259 u26 26),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1105,(R (R Z5462 u91 91) u103 103),Z1105,Z1105⟩,⟨Z2247,Z6750,Z2247,Z2247⟩,⟨(R u121 Z2979 121),(R (R Z7686 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4680,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z5689 u38 38) u102 102) u112 112),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2455,(R Z6998 u94 94),Z2455,Z2455⟩,(R Z3261 u128 128)⟩,⟨⟨(R u78 Z634 78),(R Z5200 u26 26),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1712,Z6006,Z1712,Z1712⟩,⟨Z2698,Z7219,Z2698,Z2698⟩,Z3591⟩,⟨⟨Z905,(R (R Z5326 u26 26) u91 91),Z905,Z905⟩,⟨(R Z2053 u38 38),Z6422,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u53 Z2822 53),Z7462,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z969 u91 91),(R (R Z5369 u26 26) u103 103),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 Z2128 121),(R Z6562 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2904,(R (R Z7511 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4344 u91 91) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1158,(R (R Z5529 u38 38) u102 102),Z1158,Z1158⟩,⟨Z2320,(R Z6845 u94 94),Z2320,Z2320⟩,⟨Z3052,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5076 u26 26) u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1450,(R Z5724 u103 103),Z1450,Z1450⟩,⟨Z2576,Z7069,Z2576,Z2576⟩,Z3412⟩,⟨⟨(R u15 Z708 15),(R Z5228 u112 112),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1818,Z6146,Z1818,Z1818⟩,⟨(R u53 Z2726 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4162 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R Z5406 u26 26),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2187 106),Z6662,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2928 57),(R Z7585 u92 92),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4492 u38 38) u102 102),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1186,Z5574,Z1186,Z1186⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6910,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7803,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z517,(R Z5108 u112 112),Z517,Z517⟩,⟨(R u15 Z1565 15),Z5794,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2635,(R Z7123 u92 92),Z2635,Z2635⟩,Z3472⟩,⟨⟨(R u15 Z729 15),(R (R Z5261 u103 103) u112 112),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u68 Z1859 68),Z6274,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),(R (R (R Z7352 u64 64) u92 92) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4228 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5446 u38 38) u91 91) u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2230,Z6717,Z2230,Z2230⟩,⟨(R u121 Z2944 121),(R Z7640 u92 92),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4540 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1228 96),(R (R Z5676 u38 38) u102 102),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u15 Z2416 15),(R (R Z6945 u64 64) u128 128),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3211,Z7843,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z574 68),Z5161,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z5866,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨Z2675,(R (R Z7187 u64 64) u128 128),Z2675,Z2675⟩,Z3548⟩,⟨⟨(R u65 Z854 65),Z5305,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1995,(R (R Z6348 u64 64) u128 128),Z1995,Z1995⟩,⟨(R u117 Z2786 117),Z7421,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4268 u26 26) u38 38) u102 102),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1123 u94 94),(R Z5486 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2266 u42 42),Z6773,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3000 57),(R Z7699 u92 92),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4704,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5693 u38 38) u102 102),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2461,(R (R Z7015 u64 64) u128 128),Z2461,Z2461⟩,Z3335⟩,⟨⟨(R u78 Z680 78),(R Z5205 u26 26),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u106 Z1746 106),Z6022,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2704,(R (R Z7226 u64 64) u128 128),Z2704,Z2704⟩,Z3596⟩,⟨⟨Z914,(R Z5332 u26 26),Z914,Z914⟩,⟨(R (R Z2079 u102 102) u103 103),(R (R Z6448 u64 64) u128 128),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u117 Z2843 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),(R Z5392 u26 26),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z2167 106),(R (R Z6600 u64 64) u128 128),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z2909 u128 128),(R (R Z7538 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4360 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1163,(R Z5538 u103 103),Z1163,Z1163⟩,⟨Z2334,(R (R Z6862 u64 64) u128 128),Z2334,Z2334⟩,⟨(R Z3074 u64 64),(R (R (R Z7768 u64 64) u94 94) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z5081 u26 26) u112 112),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1471,(R Z5731 u103 103),Z1471,Z1471⟩,⟨Z2598,Z7077,Z2598,Z2598⟩,Z3418⟩,⟨⟨(R u15 Z712 15),Z5233,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u4 Z1828 4),Z6170,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),(R (R Z7289 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4176,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R Z5412 u26 26),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2196,Z6674,Z2196,Z2196⟩,⟨(R u121 Z2932 121),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4501 u38 38) u102 102),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1208 u32 32),(R (R (R Z5654 u38 38) u102 102) u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2404,Z6915,Z2404,Z2404⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7816 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z5130 u38 38) u102 102),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u15 Z1569 15),Z5814,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2649,(R (R Z7144 u64 64) u128 128),Z2649,Z2649⟩,Z3495⟩,⟨⟨(R u15 Z765 15),Z5277,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1864 68),Z6298,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2752 117),Z7385,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4239,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1081,(R (R (R Z5450 u38 38) u91 91) u102 102),Z1081,Z1081⟩,⟨Z2235,(R Z6721 u94 94),Z2235,Z2235⟩,⟨(R u57 Z2948 57),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4552 u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),(R (R (R Z5680 u38 38) u102 102) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u15 Z2420 15),(R (R Z6958 u64 64) u128 128),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3235 u64 64),(R (R Z7850 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z5173 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z5966,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2683,Z7196,Z2683,Z2683⟩,Z3577⟩,⟨⟨(R Z888 u26 26),(R (R (R (R Z5315 u26 26) u38 38) u91 91) u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2003,(R Z6362 u94 94),Z2003,Z2003⟩,⟨(R u53 Z2808 53),(R Z7438 u92 92),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4290 u26 26),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1127 u94 94),(R Z5497 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u106 Z2272 106),Z6787,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3010 57),(R Z7720 u92 92),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z387,Z4732,Z387,Z387⟩,⟨Z1349,(R (R Z5697 u38 38) u102 102),Z1349,Z1349⟩,⟨Z2469,(R (R Z7030 u64 64) u128 128),Z2469,Z2469⟩,Z3351⟩,⟨⟨(R u78 Z687 78),(R (R (R Z5210 u38 38) u91 91) u102 102),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1770,Z6038,Z1770,Z1770⟩,⟨Z2709,(R (R Z7237 u64 64) u128 128),Z2709,Z2709⟩,Z3603⟩,⟨⟨Z922,(R Z5338 u26 26),Z922,Z922⟩,⟨Z2083,(R (R Z6490 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2859,Z7481,Z2859,Z2859⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4122,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R Z5396 u26 26),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z2176 106),Z6638,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2916 57),(R (R Z7565 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4388,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1174,Z5556,Z1174,Z1174⟩,⟨Z2345,(R (R Z6883 u64 64) u128 128),Z2345,Z2345⟩,⟨(R Z3099 u128 128),Z7782,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u106 Z476 106),(R Z5087 u26 26),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1496 u94 94),(R Z5738 u103 103),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2605,(R (R Z7106 u64 64) u128 128),Z2605,Z2605⟩,Z3425⟩,⟨⟨(R u15 Z717 15),(R (R (R Z5251 u38 38) u102 102) u112 112),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1836 4),Z6214,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),Z7301,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4190 u26 26),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5419 u38 38) u91 91) u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2215,(R (R Z6688 u64 64) u128 128),Z2215,Z2215⟩,⟨(R u121 Z2936 121),(R (R Z7617 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z4507 u38 38) u102 102),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1216 96),(R (R (R Z5659 u38 38) u102 102) u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u15 Z2408 15),Z6928,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3179 u64 64),(R (R Z7831 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5134 u38 38) u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u15 Z1573 15),(R Z5822 u112 112),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2662,(R (R Z7166 u64 64) u128 128),Z2662,Z2662⟩,Z3536⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5294 u112 112),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u117 Z1914 117),Z6322,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2757 53),(R (R Z7394 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4252,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1093,(R (R Z5455 u91 91) u103 103),Z1093,Z1093⟩,⟨Z2239,Z6736,Z2239,Z2239⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7677 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4656 u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),(R (R Z5685 u38 38) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z6986 u92 92),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,Z3257⟩,⟨⟨(R u15 Z615 15),(R (R Z5193 u26 26) u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1698 65),(R Z5986 u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2693,(R (R Z7201 u64 64) u128 128),Z2693,Z2693⟩,Z3583⟩,⟨⟨Z897,(R (R (R Z5320 u26 26) u91 91) u112 112),Z897,Z897⟩,⟨Z2039,Z6390,Z2039,Z2039⟩,⟨(R u53 Z2818 53),(R Z7450 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4303 u26 26),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1141,(R Z5507 u91 91),Z1141,Z1141⟩,⟨(R u106 Z2284 106),(R (R Z6805 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 Z3014 57),(R (R (R Z7729 u64 64) u92 92) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5061 u38 38) u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1403,(R (R Z5704 u38 38) u102 102),Z1403,Z1403⟩,⟨(R Z2478 u64 64),(R (R Z7035 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3357⟩,⟨⟨(R u78 Z696 78),(R (R Z5215 u91 91) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1789,Z6086,Z1789,Z1789⟩,⟨Z2715,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2715,Z2715⟩,Z3633⟩,⟨⟨Z941,(R (R (R Z5355 u26 26) u38 38) u102 102),Z941,Z941⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6514 u92 92),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2882,Z7486,Z2882,Z2882⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3877,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z966,(R (R (R Z5361 u26 26) u38 38) u102 102),Z966,Z966⟩,⟨(R u121 Z2123 121),(R Z6546 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2897,Z7498,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z171 68),(R (R (R Z4324 u38 38) u91 91) u102 102),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1155,(R (R Z5526 u38 38) u102 102),Z1155,Z1155⟩,⟨Z2316,(R (R Z6828 u64 64) u128 128),Z2316,Z2316⟩,⟨(R u121 Z3036 121),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z422 65),Z5071,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1419 u32 32),(R (R Z5718 u103 103) u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7050,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3378⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5224 u103 103),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1814 u103 103),(R Z6126 u92 92),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2722 53),(R (R Z7277 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4142 u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R Z5403 u26 26),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z2184 106),(R (R Z6652 u64 64) u128 128),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2922 57),Z7576,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4482 u38 38) u102 102),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1180,(R Z5568 u112 112),Z1180,Z1180⟩,⟨(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R Z6900 u64 64) u128 128),(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R (R Z2370 u14 14) u38 38) u42 42)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7793 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z493,(R Z5099 u91 91),Z493,Z493⟩,⟨(R (R (R Z1523 u14 14) u26 26) u32 32),(R Z5750 u103 103),(R (R (R Z1523 u14 14) u26 26) u32 32),(R (R (R Z1523 u14 14) u26 26) u32 32)⟩,⟨Z2613,Z7115,Z2613,Z2613⟩,Z3469⟩,⟨⟨(R u15 Z722 15),(R (R Z5257 u38 38) u102 102),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1853 68),(R Z6254 u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),(R (R Z7319 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3727⟩⟩,⟨⟨⟨Z88,Z4200,Z88,Z88⟩,⟨(R u117 Z1062 117),(R Z5430 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2224,(R (R Z6708 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u121 Z2941 121),(R (R Z7631 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z4528 u103 103) u112 112),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u96 Z1223 96),(R (R (R Z5673 u38 38) u102 102) u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2413,Z6942,Z2413,Z2413⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7839 u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5141 u103 103) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5841 u112 112),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2668,Z7182,Z2668,Z2668⟩,Z3543⟩,⟨⟨(R u65 Z845 65),Z5301,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1984,Z6342,Z1984,Z1984⟩,⟨(R u117 Z2781 117),(R Z7412 u92 92),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4265 u26 26) u38 38) u102 102),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1114,(R (R Z5474 u91 91) u112 112),Z1114,Z1114⟩,⟨Z2248,Z6751,Z2248,Z2248⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7687 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4684,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R (R Z5690 u38 38) u102 102) u112 112),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2456,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2456,Z2456⟩,Z3263⟩,⟨⟨(R u78 Z635 78),(R (R Z5201 u26 26) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6010,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2700,Z7220,Z2700,Z2700⟩,Z3593⟩,⟨⟨Z908,(R (R (R Z5328 u26 26) u38 38) u102 102),Z908,Z908⟩,⟨(R Z2056 u38 38),Z6426,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2833 117),Z7466,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,(R (R Z5371 u26 26) u103 103),Z970,Z970⟩,⟨(R u106 Z2163 106),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z2906 u128 128),(R (R (R Z7521 u64 64) u92 92) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z175,(R Z4348 u91 91),Z175,Z175⟩,⟨Z1160,(R (R Z5530 u38 38) u102 102),Z1160,Z1160⟩,⟨Z2321,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2321,Z2321⟩,⟨Z3068,(R Z7763 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5077 u26 26) u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1455,(R (R Z5725 u103 103) u112 112),Z1455,Z1455⟩,⟨Z2581,(R Z7071 u92 92),Z2581,Z2581⟩,Z3413⟩,⟨⟨(R u15 Z709 15),Z5229,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u4 Z1822 4),Z6150,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),Z7284,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4164 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R Z5408 u26 26),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2188 106),Z6666,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2929 57),(R Z7586 u92 92),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R Z4493 u38 38) u102 102),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1189,Z5582,Z1189,Z1189⟩,⟨Z2401,Z6911,Z2401,Z2401⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7806,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z5112,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1566,Z5795,Z1566,Z1566⟩,⟨Z2639,(R (R (R Z7127 u64 64) u92 92) u128 128),Z2639,Z2639⟩,Z3489⟩,⟨⟨(R u15 Z730 15),(R Z5264 u103 103),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u68 Z1860 68),Z6286,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4232,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R (R Z5447 u38 38) u91 91) u102 102) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2232,Z6718,Z2232,Z2232⟩,⟨(R u121 Z2945 121),(R Z7641 u92 92),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4543 u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1231,(R (R Z5677 u38 38) u102 102),Z1231,Z1231⟩,⟨(R u15 Z2417 15),Z6946,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3232 u64 64),(R (R Z7845 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z5165 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z5895,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨Z2677,(R Z7191 u92 92),Z2677,Z2677⟩,Z3550⟩,⟨⟨Z859,Z5308,Z859,Z859⟩,⟨Z1998,Z6350,Z1998,Z1998⟩,⟨(R u117 Z2788 117),(R (R Z7422 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4270 u26 26) u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1124 u94 94),(R Z5487 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2268 u42 42),(R (R Z6778 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3001 57),(R (R (R Z7704 u64 64) u92 92) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4716,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1343,(R (R Z5694 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2463,(R (R Z7021 u64 64) u128 128),Z2463,Z2463⟩,Z3337⟩,⟨⟨(R u78 Z682 78),(R Z5206 u26 26),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u106 Z1752 106),(R (R Z6026 u64 64) u128 128),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2705,Z7232,Z2705,Z2705⟩,Z3599⟩,⟨⟨Z915,(R (R Z5333 u26 26) u112 112),Z915,Z915⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R Z6454 u94 94),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u117 Z2845 117),Z7474,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z980 4),(R Z5393 u26 26),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z2169 106),(R (R Z6626 u64 64) u128 128),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z2910 u128 128),(R (R Z7551 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4364 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1164,(R Z5539 u103 103),Z1164,Z1164⟩,⟨Z2336,(R (R Z6873 u64 64) u128 128),Z2336,Z2336⟩,⟨(R Z3075 u64 64),(R (R Z7775 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R Z5083 u26 26),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨Z1472,(R (R Z5734 u103 103) u112 112),Z1472,Z1472⟩,⟨Z2599,(R (R Z7081 u64 64) u128 128),Z2599,Z2599⟩,Z3420⟩,⟨⟨(R u15 Z713 15),Z5234,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1831 4),Z6174,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),Z7290,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4180,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1030 53),(R Z5413 u26 26),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2198,Z6678,Z2198,Z2198⟩,⟨(R u121 Z2933 121),Z7597,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4504 u38 38) u102 102),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 Z1210 96),(R (R (R Z5655 u38 38) u102 102) u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u15 Z2405 15),(R (R Z6916 u64 64) u128 128),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7817 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z5131 u38 38) u102 102) u112 112),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u15 Z1570 15),(R Z5817 u112 112),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2659,(R (R Z7151 u64 64) u128 128),Z2659,Z2659⟩,Z3498⟩,⟨⟨(R u15 Z767 15),Z5281,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,Z6302,Z1871,Z1871⟩,⟨Z2753,(R (R Z7387 u64 64) u128 128),Z2753,Z2753⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4240,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,(R (R (R Z5451 u38 38) u91 91) u102 102),Z1087,Z1087⟩,⟨Z2236,Z6725,Z2236,Z2236⟩,⟨(R u57 Z2951 57),(R (R Z7659 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4616,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),(R (R Z5681 u38 38) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u15 Z2421 15),(R (R Z6970 u64 64) u128 128),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3237,(R (R Z7852 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z590 68),(R Z5174 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1663 1),Z5974,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2684,Z7198,Z2684,Z2684⟩,Z3579⟩,⟨⟨(R Z890 u26 26),(R (R (R Z5316 u26 26) u91 91) u103 103),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z2030,Z6374,Z2030,Z2030⟩,⟨(R u53 Z2809 53),(R Z7439 u92 92),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3795⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4291 u26 26),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1128 u94 94),(R Z5501 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2276,(R (R Z6792 u64 64) u128 128),Z2276,Z2276⟩,⟨(R u57 Z3011 57),(R (R (R Z7722 u64 64) u92 92) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5057 u26 26),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R (R Z5698 u38 38) u102 102),Z1358,Z1358⟩,⟨Z2472,Z7031,Z2472,Z2472⟩,Z3352⟩,⟨⟨(R u78 Z689 78),(R (R Z5211 u91 91) u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1782,Z6042,Z1782,Z1782⟩,⟨Z2710,(R Z7242 u92 92),Z2710,Z2710⟩,Z3613⟩,⟨⟨Z935,(R Z5339 u26 26),Z935,Z935⟩,⟨(R u57 Z2095 57),(R (R Z6492 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,(R (R Z7482 u64 64) u128 128),Z2878,Z2878⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4124,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R (R Z5398 u26 26) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2177 106),Z6642,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2917 57),(R (R Z7566 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4408,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1176,Z5557,Z1176,Z1176⟩,⟨Z2346,Z6884,Z2346,Z2346⟩,⟨(R (R Z3100 u92 92) u128 128),Z7784,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z5090 u38 38) u91 91) u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1497 u94 94),(R Z5743 u103 103),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2607,Z7111,Z2607,Z2607⟩,Z3462⟩,⟨⟨(R u15 Z718 15),(R (R Z5252 u38 38) u102 102),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1837 4),Z6226,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2739 117),Z7303,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4191 u26 26),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5423 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2216,(R (R Z6698 u64 64) u128 128),Z2216,Z2216⟩,⟨(R u121 Z2937 121),Z7620,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4508 u38 38) u102 102),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u96 Z1217 96),(R (R (R Z5660 u38 38) u102 102) u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2409,(R (R Z6931 u64 64) u128 128),Z2409,Z2409⟩,⟨(R Z3180 u64 64),(R (R Z7832 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5135 u38 38) u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1581 96),Z5826,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2663,(R (R Z7169 u64 64) u128 128),Z2663,Z2663⟩,Z3538⟩,⟨⟨Z811,(R Z5296 u112 112),Z811,Z811⟩,⟨(R u117 Z1917 117),Z6326,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2758 53),Z7395,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4254 u26 26) u91 91),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1094,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1094,Z1094⟩,⟨Z2240,Z6740,Z2240,Z2240⟩,⟨(R u121 Z2976 121),(R (R Z7681 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4665 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1282 u91 91),(R (R Z5686 u38 38) u102 102),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6989 u92 92),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u78 Z631 78),(R Z5194 u26 26),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1700 65),(R Z5990 u94 94),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2694,Z7202,Z2694,Z2694⟩,Z3585⟩,⟨⟨Z899,(R (R Z5322 u26 26) u91 91),Z899,Z899⟩,⟨Z2047,Z6394,Z2047,Z2047⟩,⟨(R u53 Z2819 53),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4304 u26 26),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1146,(R (R (R Z5521 u38 38) u102 102) u103 103),Z1146,Z1146⟩,⟨(R Z2293 u112 112),Z6809,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u57 Z3015 57),(R (R (R Z7731 u64 64) u92 92) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z398 1),Z5064,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1404,(R (R Z5705 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7036 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3359⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5216 u91 91),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1793,Z6094,Z1793,Z1793⟩,⟨Z2716,Z7259,Z2716,Z2716⟩,Z3635⟩,⟨⟨Z942,(R (R (R (R Z5356 u26 26) u38 38) u102 102) u112 112),Z942,Z942⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6526 u92 92),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z2883 u64 64),(R (R Z7487 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z967 u91 91),(R (R (R Z5362 u26 26) u38 38) u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u121 Z2125 121),(R Z6550 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2898,(R (R Z7500 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4328 u91 91) u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1156,(R (R Z5527 u38 38) u102 102),Z1156,Z1156⟩,⟨Z2318,(R Z6833 u92 92),Z2318,Z2318⟩,⟨(R u121 Z3037 121),(R Z7756 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5073 u26 26) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5721 u103 103),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7052 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3380⟩,⟨⟨(R u15 Z706 15),Z5226,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1815,(R Z6130 u94 94),Z1815,Z1815⟩,⟨(R u53 Z2724 53),Z7278,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4144 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R Z5404 u26 26),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2185 106),Z6654,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2926 57),(R (R Z7577 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z225,(R (R Z4484 u38 38) u102 102),Z225,Z225⟩,⟨Z1181,(R Z5570 u112 112),Z1181,Z1181⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6902,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7795 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z5103 u38 38) u102 102),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1553,(R Z5789 u112 112),Z1553,Z1553⟩,⟨Z2623,(R (R Z7117 u64 64) u128 128),Z2623,Z2623⟩,Z3470⟩,⟨⟨(R u15 Z723 15),(R Z5259 u103 103),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1854 68),Z6266,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),(R (R Z7331 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4208 u38 38) u102 102),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),(R (R (R (R Z5443 u38 38) u91 91) u102 102) u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2225,(R (R Z6710 u64 64) u128 128),Z2225,Z2225⟩,⟨(R u121 Z2942 121),(R (R Z7632 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4532 u103 103),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1224,(R (R Z5674 u38 38) u102 102),Z1224,Z1224⟩,⟨(R u15 Z2414 15),Z6943,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z7841 u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R Z5144 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1640 96),(R Z5843 u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2670,Z7184,Z2670,Z2670⟩,Z3546⟩,⟨⟨(R u65 Z849 65),Z5303,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1986,(R (R Z6345 u64 64) u128 128),Z1986,Z1986⟩,⟨(R u117 Z2783 117),Z7415,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4266 u26 26) u38 38) u102 102),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1115,(R (R Z5481 u91 91) u112 112),Z1115,Z1115⟩,⟨Z2259,Z6761,Z2259,Z2259⟩,⟨(R u121 Z2981 121),(R (R Z7695 u92 92) u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4696,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1338 u92 92),(R (R (R Z5691 u38 38) u102 102) u112 112),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2458,Z7003,Z2458,Z2458⟩,Z3317⟩,⟨⟨(R Z651 u79 79),(R Z5203 u26 26),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1736 u42 42),Z6014,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2701,Z7221,Z2701,Z2701⟩,Z3594⟩,⟨⟨Z911,(R (R Z5329 u26 26) u103 103),Z911,Z911⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),Z6442,(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u117 Z2834 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R (R Z5372 u26 26) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z2164 106),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2907 u128 128),(R Z7528 u94 94),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4352 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1161,(R (R Z5531 u38 38) u102 102),Z1161,Z1161⟩,⟨Z2323,Z6850,Z2323,Z2323⟩,⟨Z3072,(R (R (R Z7765 u64 64) u94 94) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z431 65),(R Z5079 u26 26),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1469,(R Z5728 u103 103),Z1469,Z1469⟩,⟨Z2582,Z7074,Z2582,Z2582⟩,Z3415⟩,⟨⟨(R u15 Z710 15),Z5231,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1825 4),Z6162,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),(R (R Z7286 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4170,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1018 u92 92),(R Z5409 u26 26),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2189,(R (R Z6669 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u121 Z2930 121),(R (R (R Z7587 u64 64) u92 92) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R (R Z4496 u38 38) u102 102),(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨(R Z1203 u32 32),Z5583,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2402,Z6913,Z2402,Z2402⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7807 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z5127 u38 38) u102 102) u103 103),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u15 Z1567 15),(R Z5798 u112 112),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2645,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2645,Z2645⟩,Z3491⟩,⟨⟨(R u15 Z731 15),(R Z5265 u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u68 Z1862 68),(R (R Z6292 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2749 117),Z7364,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4236,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1070,(R (R (R Z5448 u38 38) u91 91) u102 102),Z1070,Z1070⟩,⟨Z2233,Z6719,Z2233,Z2233⟩,⟨Z2946,(R (R (R Z7642 u64 64) u92 92) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z340 4),(R Z4544 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1235,(R (R Z5678 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2418,Z6947,Z2418,Z2418⟩,⟨(R Z3233 u64 64),(R (R Z7847 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z5168,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5954,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2680,(R Z7192 u94 94),Z2680,Z2680⟩,Z3574⟩,⟨⟨Z864,Z5310,Z864,Z864⟩,⟨Z2001,Z6354,Z2001,Z2001⟩,⟨Z2806,(R (R Z7433 u64 64) u128 128),Z2806,Z2806⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4281 u26 26),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1125,(R (R Z5492 u91 91) u112 112),Z1125,Z1125⟩,⟨(R u106 Z2270 106),Z6780,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3002 57),(R (R (R Z7711 u64 64) u92 92) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4724,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1346,(R (R Z5695 u38 38) u102 102),Z1346,Z1346⟩,⟨Z2465,Z7024,Z2465,Z2465⟩,Z3339⟩,⟨⟨(R u78 Z683 78),(R Z5207 u26 26),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1761 u102 102),(R (R Z6028 u64 64) u128 128),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2706,Z7233,Z2706,Z2706⟩,Z3601⟩,⟨⟨Z916,(R Z5336 u26 26),Z916,Z916⟩,⟨(R (R Z2081 u103 103) u112 112),Z6470,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u117 Z2847 117),Z7477,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z5394 u26 26),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z2173 106),Z6630,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z2911 u128 128),(R (R Z7556 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4376 u38 38) u102 102),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1165,(R Z5540 u103 103),Z1165,Z1165⟩,⟨Z2342,Z6878,Z2342,Z2342⟩,⟨Z3086,Z7780,Z3086,Z3086⟩⟩,⟨⟨(R u78 Z472 78),(R Z5084 u26 26),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1473,(R (R Z5736 u103 103) u112 112),Z1473,Z1473⟩,⟨Z2601,(R (R Z7094 u64 64) u128 128),Z2601,Z2601⟩,Z3422⟩,⟨⟨(R u15 Z714 15),(R (R Z5249 u38 38) u102 102),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1833 4),(R Z6190 u92 92),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),(R (R Z7291 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4186,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5415 u26 26),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2210,Z6682,Z2210,Z2210⟩,⟨(R u121 Z2934 121),Z7599,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z277 u102 102),(R (R Z4505 u38 38) u102 102),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1212,(R (R (R (R Z5656 u38 38) u102 102) u103 103) u112 112),Z1212,Z1212⟩,⟨Z2406,Z6917,Z2406,Z2406⟩,⟨Z3158,(R (R Z7822 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5132 u38 38) u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1571,(R Z5819 u112 112),Z1571,Z1571⟩,⟨Z2660,(R (R Z7157 u64 64) u128 128),Z2660,Z2660⟩,Z3505⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5288,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u53 Z1885 53),(R Z6310 u94 94),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2754 53),(R (R Z7391 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4244,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1088,(R (R (R Z5452 u38 38) u91 91) u102 102),Z1088,Z1088⟩,⟨Z2237,(R (R Z6730 u64 64) u128 128),Z2237,Z2237⟩,⟨(R u121 Z2973 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4650 u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),(R (R Z5683 u38 38) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2439,(R Z6972 u94 94),Z2439,Z2439⟩,Z3255⟩,⟨⟨(R Z595 u92 92),(R Z5176 u112 112),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1689 65),Z5978,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2689,Z7199,Z2689,Z2689⟩,Z3581⟩,⟨⟨Z892,(R (R Z5318 u26 26) u91 91),Z892,Z892⟩,⟨Z2035,Z6378,Z2035,Z2035⟩,⟨(R u53 Z2810 53),(R Z7442 u92 92),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4294 u26 26),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1129,(R Z5504 u91 91),Z1129,Z1129⟩,⟨Z2278,Z6793,Z2278,Z2278⟩,⟨(R u57 Z3012 57),(R (R (R Z7726 u64 64) u92 92) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5058 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1364,(R (R Z5702 u38 38) u102 102),Z1364,Z1364⟩,⟨(R Z2475 u64 64),(R (R Z7033 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3353⟩,⟨⟨(R u78 Z691 78),(R Z5213 u91 91),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1787,Z6054,Z1787,Z1787⟩,⟨Z2713,(R (R (R Z7247 u64 64) u92 92) u128 128),Z2713,Z2713⟩,Z3620⟩,⟨⟨Z938,(R (R (R (R Z5352 u26 26) u38 38) u102 102) u103 103),Z938,Z938⟩,⟨(R u57 Z2100 57),(R Z6506 u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2880 u64 64),Z7483,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4126 u26 26),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),(R (R Z5399 u26 26) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z2178 106),Z6646,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2918 57),(R Z7567 u92 92),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4412,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1177,(R Z5559 u112 112),Z1177,Z1177⟩,⟨Z2347,Z6889,Z2347,Z2347⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7786 u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z5091 u91 91) u103 103),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1498 u94 94),(R Z5744 u103 103),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2608,Z7112,Z2608,Z2608⟩,Z3463⟩,⟨⟨(R u15 Z719 15),(R (R Z5254 u38 38) u102 102),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1838 4),(R (R Z6232 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),Z7304,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4192 u26 26),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5424 u91 91) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2220,(R (R Z6700 u64 64) u128 128),Z2220,Z2220⟩,⟨(R u121 Z2938 121),(R (R Z7622 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z304,(R (R Z4512 u38 38) u102 102),Z304,Z304⟩,⟨(R u96 Z1219 96),(R (R (R Z5661 u38 38) u102 102) u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u15 Z2410 15),Z6933,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R Z3182 u64 64),Z7834,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z5136 u38 38) u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1583 96),Z5830,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2665,(R (R Z7171 u64 64) u128 128),Z2665,Z2665⟩,Z3539⟩,⟨⟨(R u1 Z814 1),Z5298,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6330,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2760 53),(R (R Z7396 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4256 u26 26) u91 91),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1098,(R (R Z5458 u91 91) u103 103),Z1098,Z1098⟩,⟨Z2241,Z6742,Z2241,Z2241⟩,⟨(R u121 Z2977 121),Z7682,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4674,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1322,(R (R (R Z5687 u38 38) u102 102) u112 112),Z1322,Z1322⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z6991 u64 64) u92 92) u128 128),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5196 u26 26) u38 38) u102 102),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1703 65),Z5994,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2695,(R (R Z7214 u64 64) u128 128),Z2695,Z2695⟩,Z3586⟩,⟨⟨Z901,(R (R Z5324 u26 26) u91 91),Z901,Z901⟩,⟨Z2050,(R (R Z6398 u64 64) u128 128),Z2050,Z2050⟩,⟨(R u53 Z2820 53),Z7455,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4307 u26 26),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1151,(R (R Z5523 u38 38) u102 102),Z1151,Z1151⟩,⟨Z2295,Z6810,Z2295,Z2295⟩,⟨(R u121 Z3026 121),(R (R (R Z7732 u64 64) u92 92) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z415 65),Z5065,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R Z5706 u38 38) u102 102),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7038,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3373⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5219 u91 91),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1799,(R (R Z6098 u64 64) u128 128),Z1799,Z1799⟩,⟨Z2717,(R (R Z7264 u64 64) u128 128),Z2717,Z2717⟩,Z3637⟩,⟨⟨Z944,(R (R (R Z5357 u26 26) u38 38) u102 102),Z944,Z944⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z6530 u64 64) u92 92) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2891,(R (R Z7488 u64 64) u128 128),Z2891,Z2891⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25766 ok25766)
