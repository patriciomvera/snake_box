import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s37650 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227913) (lf 8560009903114404757516) (lf 155653)) (node (lf 810740302977712260) (lf 1135009369739460666) (lf 8560081973902582349860) (lf 810740302977712260)) (node (lf 69823216705567) (lf 963864884968865836) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709622460577) (lf 1080987063388209236) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7379454317793767374980) (lf 3162439) (lf 8560027918612425900046) (lf 7379454317793767374980)) (node (lf 103915728511147) (lf 1144027563976278094) (lf 14765572166) (lf 103915728511147)) (node (lf 1663051) (lf 113261777895476) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 1044959917515800588) (lf 1958115) (lf 1958115))) (node (node (lf 1812111379) (lf 3408241) (lf 101165002326036) (lf 1812111379)) (node (lf 132503030833297) (lf 1080990363466727526) (lf 132503030833297) (lf 132503030833297)) (node (lf 44535523156041) (lf 1144016568389943354) (lf 44535523156041) (lf 44535523156041)) (node (lf 1085498367919587536) (lf 1022413883174158368) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 102264984453258) (lf 94563637493767) (lf 990882088310046746) (lf 102264984453258)) (node (lf 855785096216887446) (lf 113255335444510) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 135804116066455) (lf 136355548954736) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 936853182742134846) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335431) (lf 3326231) (lf 7231979437793722482700) (lf 1335431)) (node (lf 3825541159) (lf 1106010) (lf 8560118003799113007142) (lf 3825541159)) (node (lf 55530505150531) (lf 11677630510) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563297027211302) (lf 1117010363385856086) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5167521805) (lf 3293521) (lf 104463134605326) (lf 5167521805)) (node (lf 8707709976289488486564) (lf 138547391594580) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921925) (lf 1116991671688134708) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693645) (lf 1022401787740766228) (lf 7315693645) (lf 7315693645))) (node (node (lf 5704458261) (lf 3375485) (lf 114359142055956) (lf 5704458261)) (node (lf 1532083) (lf 94564040146974) (lf 1532083) (lf 1532083)) (node (lf 132505178595529) (lf 139651667968076) (lf 132505178595529) (lf 132505178595529)) (node (lf 111830139851395718072385586) (lf 1022420480512458788) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18144022454295) (lf 95666437783598) (lf 107762474844186) (lf 18144022454295)) (node (lf 136901614280873) (lf 117654455762974) (lf 136901614280873) (lf 136901614280873)) (node (lf 136904298930391) (lf 1117004865827717196) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521933496) (lf 16846028880) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1351813) (lf 3227943) (lf 5903624714399380570126) (lf 1351813)) (node (lf 15637815465) (lf 16912449541) (lf 114361021104176) (lf 15637815465)) (node (lf 98531217821732469624815622) (lf 7896134300734210031662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227529) (lf 139646433263706) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81605370723237347941498886) (lf 3359067) (lf 5903651739295679725588) (lf 81605370723237347941498886)) (node (lf 97318524510351) (lf 123154228576346) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323533) (lf 123157785346106) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 16845537300) (lf 8523735143) (lf 8523735143))) (node (node (lf 1677910037) (lf 98964972404766) (lf 7010483406417541988374) (lf 1677910037)) (node (lf 103916265447603) (lf 1144013269854748702) (lf 103916265447603) (lf 103916265447603)) (node (lf 5839167571) (lf 16643981396) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 936839988602601510) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6509830175) (lf 12080685108) (lf 7969786161343779700768) (lf 6509830175)) (node (lf 103916399583387) (lf 136347495727134) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218701) (lf 1135020364117213262) (lf 139103322218701) (lf 139103322218701)) (node (lf 1711436586065756220) (lf 78074720927756) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 79791760605869320014184452) (lf 3424565) (lf 7010456380421731205134) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 1035940073407561804) (lf 118759872987196) (lf 1417261)) (node (lf 5436416069) (lf 1080959575597465646) (lf 5436416069) (lf 5436416069)) (node (lf 1117024664621220008) (lf 1022395190134030348) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 3288604689) (lf 3506533) (lf 7969714097152671875092) (lf 3288604689)) (node (lf 1450033) (lf 1080987064797626464) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 102260621869114) (lf 114912858300615) (lf 114912858300615)) (node (lf 9372026984762097385646) (lf 1022408385213284378) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14563877013) (lf 123154362794014) (lf 114359276273686) (lf 14563877013)) (node (lf 9002857884217955877012) (lf 15033171998) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419557713788998) (lf 17046683738) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523817079) (lf 936849884207251512) (lf 8523817079) (lf 8523817079))) (node (node (lf 11208532131) (lf 1135006071204577332) (lf 107762877497376) (lf 11208532131)) (node (lf 68723570810925) (lf 112161729380396) (lf 68723570810925) (lf 68723570810925)) (node (lf 17047404750) (lf 9371954909019137376334) (lf 17047404750) (lf 17047404750)) (node (lf 14093884496544902529086) (lf 5903651734897633214476) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 286731) (lf 3195149) (lf 7010501415318493364236) (lf 286731)) (node (lf 56628003282983) (lf 13690830855) (lf 101166076067876) (lf 56628003282983)) (node (lf 140200551866543) (lf 9372080991117006307372) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892579) (lf 136347495727188) (lf 1892579) (lf 1892579))) (node (node (lf 9597722763) (lf 3342663) (lf 91268994875406) (lf 9597722763)) (node (lf 103915460059277) (lf 8926216276) (lf 14765654096) (lf 103915460059277)) (node (lf 5167996939) (lf 123157382692916) (lf 5167996939) (lf 5167996939)) (node (lf 1859787) (lf 1022398488803180558) (lf 1859787) (lf 1859787))) (node (node (lf 10134659219) (lf 3359091) (lf 7231979442191768993812) (lf 10134659219)) (node (lf 1080961229026328720) (lf 1135039056419192944) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62128917192783) (lf 9372026955618059157562) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367650955440) (lf 1022424878290599968) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 4093911067) (lf 1008900883591462956) (lf 990888685379911706) (lf 4093911067)) (node (lf 1107989974287171734) (lf 1080977167783411742) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 66526426882133) (lf 139654620758136) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466164280) (lf 1022435875822960708) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1597579) (lf 3359007) (lf 990899679556829196) (lf 1597579)) (node (lf 7046766629) (lf 15033491552) (lf 14765309990) (lf 7046766629)) (node (lf 55531042054213) (lf 11677761582) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 9371981935014948159574) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552835723) (lf 3424597) (lf 108861181181966) (lf 112711552835723)) (node (lf 8707709976289488437388) (lf 117656670388310) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12248998395249496195084) (lf 9371954894725486215220) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315497005) (lf 1022418280415428628) (lf 7315497005) (lf 7315497005))) (node (node (lf 83572884127876) (lf 3473789) (lf 1044956069761974292) (lf 83572884127876)) (node (lf 12550824083) (lf 1144008871808172062) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353741) (lf 13825245262) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007251) (lf 936838889090973732) (lf 2007251) (lf 2007251))) (node (node (lf 34636831121431) (lf 95666437832750) (lf 990910675612794906) (lf 34636831121431)) (node (lf 34638710399003) (lf 1144031961552699422) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930329) (lf 9371954907919625748556) (lf 136904298930329) (lf 136904298930329)) (node (lf 1121530463204868280) (lf 16846094424) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 319495) (lf 3440941) (lf 81373390077966) (lf 319495)) (node (lf 3959791659) (lf 17046683653) (lf 127555160834096) (lf 3959791659)) (node (lf 127008023044291) (lf 9150512897748741242926) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807751456828358694338600) (lf 1144040757645852762) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 927820697673220230) (lf 3490139) (lf 7305604288900155785236) (lf 927820697673220230)) (node (lf 105015240155279) (lf 126452763508826) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132676) (lf 136351925076026) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 1022413882503069718) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214797333) (lf 1089566) (lf 990879889018322966) (lf 2214797333)) (node (lf 103916265447573) (lf 102260621656094) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134467) (lf 123159664394326) (lf 14430134467) (lf 14430134467)) (node (lf 8121131093) (lf 15235072038) (lf 8121131093) (lf 8121131093))) (node (node (lf 10625756950164884619280) (lf 98964972666932) (lf 101165807632416) (lf 10625756950164884619280)) (node (lf 9224227824150620029082) (lf 1144040757645852702) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553499295948) (lf 8486466157483194499150) (lf 138553499295948) (lf 138553499295948)) (node (lf 139104664395965) (lf 6493920523659648335884) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1384583) (lf 3309881) (lf 84671925010446) (lf 1384583)) (node (lf 33538393350181) (lf 1135019265209892940) (lf 14765506622) (lf 33538393350181)) (node (lf 7047094345) (lf 1080959575597547566) (lf 7047094345) (lf 7047094345)) (node (lf 892971) (lf 1022405085738827788) (lf 892971) (lf 892971))) (node (node (lf 10805715087) (lf 3457383) (lf 6493992585651732906004) (lf 10805715087)) (node (lf 62125695688745) (lf 1144037459715145824) (lf 62125695688745) (lf 62125695688745)) (node (lf 131405666967751) (lf 1144016568389894202) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722695761) (lf 846761398985261082) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7969822190145161576596) (lf 138546786844677) (lf 6051252716781923729434) (lf 7969822190145161576596)) (node (lf 12416606359) (lf 16643981342) (lf 12416606359) (lf 12416606359)) (node (lf 14564384979) (lf 136354475212896) (lf 14564384979) (lf 14564384979)) (node (lf 8523800663) (lf 15235219512) (lf 8523800663) (lf 8523800663))) (node (node (lf 8338730055520019054755) (lf 1144013270459334708) (lf 108862389141536) (lf 8338730055520019054755)) (node (lf 139100906021045) (lf 11543461932) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556769312) (lf 9298276019115222040654) (lf 193520556769312) (lf 193520556769312)) (node (lf 1148555360443678910) (lf 7674539165976971395084) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 548899) (lf 3260687) (lf 7231916387398939181068) (lf 548899)) (node (lf 11745419427) (lf 688133) (lf 990899681167441956) (lf 11745419427)) (node (lf 13356277955) (lf 7600896323561772761134) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 1135039055815114836) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10403045515) (lf 3490125) (lf 990888684574605326) (lf 10403045515)) (node (lf 103915728511117) (lf 8926298196) (lf 127557845188696) (lf 103915728511117)) (node (lf 6107521035) (lf 136351522422836) (lf 6107521035) (lf 6107521035)) (node (lf 1663147) (lf 1022413881966198798) (lf 1663147) (lf 1663147))) (node (node (lf 10403111059) (lf 3375481) (lf 7969876226739257507860) (lf 10403111059)) (node (lf 3959857203) (lf 1144050653720461432) (lf 3959857203) (lf 3959857203)) (node (lf 101553310987325458780586000) (lf 117661435084876) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958547) (lf 124809335013408) (lf 958547) (lf 958547))) (node (node (lf 2214764557) (lf 1135001673023848492) (lf 7969840201240773361690) (lf 2214764557)) (node (lf 11511308765289616048152) (lf 6040485918) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426865737) (lf 9371873843126332932172) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775456473) (lf 124809335324742) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 7158066364012550996100) (lf 3178785) (lf 114358605185036) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 1106020) (lf 101166881374256) (lf 11342766245)) (node (lf 918844288368394372) (lf 138550143057966) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394278) (lf 9372081014206750490710) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918828891447050372) (lf 3408215) (lf 14765113358) (lf 918828891447050372)) (node (lf 34637904994343) (lf 1035945571099918422) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301387) (lf 9372026952319524274228) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484301) (lf 1130511268542185492) (lf 16980484301) (lf 16980484301))) (node (node (lf 1237015) (lf 3383707) (lf 6936669408524805292054) (lf 1237015)) (node (lf 33538930286629) (lf 1080959575597105182) (lf 33538930286629) (lf 33538930286629)) (node (lf 132506252353681) (lf 138552290541646) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023635) (lf 1044959919126413348) (lf 2023635) (lf 2023635))) (node (node (lf 34636696870927) (lf 1080959575597105157) (lf 127553684439066) (lf 34636696870927)) (node (lf 94905178124558541550600218) (lf 131948912263198) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117012018962432152) (lf 1144026463994675276) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1007707) (lf 15571116136) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1368199) (lf 3408175) (lf 6936651389728249266190) (lf 1368199)) (node (lf 12550774955) (lf 927853682350473292) (lf 14765457464) (lf 12550774955)) (node (lf 8486466154191170060422) (lf 1080959575597416494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 1144037459110953056) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1187857) (lf 3408225) (lf 8559982885914686996500) (lf 1187857)) (node (lf 96218744414351) (lf 138547391594586) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 918836584605384762) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194319) (lf 1022431474689376278) (lf 16175194319) (lf 16175194319))) (node (node (lf 5972959257) (lf 112159246352414) (lf 990893083158052886) (lf 5972959257)) (node (lf 103915996881045) (lf 1116994970222805022) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 138552827412566) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566517) (lf 1022425978875985968) (lf 8389566517) (lf 8389566517))) (node (node (lf 15033704592) (lf 1008905281503756340) (lf 8560136014899087638560) (lf 15033704592)) (node (lf 1548349) (lf 1144050653250650142) (lf 1548349) (lf 1548349)) (node (lf 17114603735) (lf 113256409284686) (lf 17114603735) (lf 17114603735)) (node (lf 1139548161054572732) (lf 7674512144379207122956) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1384581) (lf 3473723) (lf 7010483402019495477262) (lf 1384581)) (node (lf 59926672416781) (lf 113255335444487) (lf 8560226106682844512324) (lf 59926672416781)) (node (lf 14564270279) (lf 9298239972726016966702) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 1022418279878557708) (lf 811051) (lf 811051))) (node (node (lf 11879456909) (lf 3342697) (lf 990882087907393556) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 131948912345095) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131405666967695) (lf 9150548933142830039098) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510795824) (lf 1022431474957811738) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6107389979) (lf 139647037456414) (lf 7010483408616565243930) (lf 6107389979)) (node (lf 12416508055) (lf 112155823800350) (lf 12416508055) (lf 12416508055)) (node (lf 14564384919) (lf 16107044964) (lf 14564384919) (lf 14564384919)) (node (lf 16712130775) (lf 1022431477239513148) (lf 16712130775) (lf 16712130775))) (node (node (lf 55528894308389) (lf 927843786745823290) (lf 990910676015448096) (lf 55528894308389)) (node (lf 1135011022429913260) (lf 136350985551916) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101305041) (lf 1080981565829988436) (lf 15101305041) (lf 15101305041)) (node (lf 3293443) (lf 84671790792716) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3162391) (lf 101164465455116) (lf 1335429)) (node (lf 8486285992611741450374) (lf 14362386518) (lf 14765293604) (lf 8486285992611741450374)) (node (lf 14161600707) (lf 9150422825756193669166) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 1144052852273938516) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624369291) (lf 3490127) (lf 990895281644470286) (lf 13624369291)) (node (lf 130304812884133) (lf 131950321729620) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893198019) (lf 9371864822732938641460) (lf 13893198019) (lf 13893198019)) (node (lf 8389533805) (lf 124809334865934) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161240211) (lf 3473785) (lf 990900779605344276) (lf 14161240211)) (node (lf 1482931) (lf 1144052852273938439) (lf 1482931) (lf 1482931)) (node (lf 114912858317001) (lf 126457528238156) (lf 114912858317001) (lf 114912858317001)) (node (lf 974899) (lf 16845635616) (lf 974899) (lf 974899))) (node (node (lf 1279039888104259596) (lf 11678031918) (lf 990896381961420826) (lf 1279039888104259596)) (node (lf 12416622745) (lf 136347495596062) (lf 12416622745) (lf 12416622745)) (node (lf 103971162662587912732344344) (lf 8486466156383682871372) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905641238713) (lf 1022435876628267088) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 303109) (lf 3227941) (lf 14765096972) (lf 303109)) (node (lf 11879653541) (lf 16107217008) (lf 990899681972748336) (lf 11879653541)) (node (lf 1630279) (lf 8855355985369596788782) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 126450683117658) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 43433863553039) (lf 3178841) (lf 6789077440436839301140) (lf 43433863553039)) (node (lf 34637770711055) (lf 1117010364258517078) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301381) (lf 113262180548666) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211047) (lf 1022435872601735188) (lf 7584211047) (lf 7584211047))) (node (node (lf 14429659287) (lf 3506559) (lf 84672461881366) (lf 14429659287)) (node (lf 93091568025198314593337380) (lf 927840484519739422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855446076609906966672) (lf 15033172052) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2056371) (lf 1022418281623388198) (lf 2056371) (lf 2056371))) (node (node (lf 10551816850382935736334) (lf 1116988373152940039) (lf 91270202834976) (lf 10551816850382935736334)) (node (lf 105016045559979) (lf 1135030259721961502) (lf 105016045559979) (lf 105016045559979)) (node (lf 1558312547387064346) (lf 9372026965513663807564) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2056379) (lf 6051171644292049518604) (lf 2056379) (lf 2056379)))) (node (node (node (lf 335879) (lf 3244337) (lf 990874390923231246) (lf 335879)) (node (lf 11745452171) (lf 112159112249420) (lf 108864268189756) (lf 11745452171)) (node (lf 4899528773) (lf 8855401021365870575662) (lf 4899528773) (lf 4899528773)) (node (lf 1117024664621465768) (lf 1135043453861691492) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5435957263) (lf 3375461) (lf 6936696429023057936404) (lf 5435957263)) (node (lf 8781505959783715651750) (lf 139647037456474) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920481182758551622) (lf 9150512904345811009594) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040911023) (lf 15234940950) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416393367) (lf 117656670355486) (lf 103364159832086) (lf 12416393367)) (node (lf 6936804533563976614036) (lf 13825064990) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308436063486509076) (lf 15435874394) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16980582645) (lf 1044959919931719728) (lf 16980582645) (lf 16980582645))) (node (node (lf 2617548835) (lf 1035926879268028468) (lf 990896382364074016) (lf 2617548835)) (node (lf 4094124077) (lf 8855247897879028072492) (lf 4094124077) (lf 4094124077)) (node (lf 15034138830) (lf 1135020364117262414) (lf 15034138830) (lf 15034138830)) (node (lf 1720444884832141422) (lf 81373255860236) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1646737) (lf 3547567) (lf 990879888481452046) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 113258623959118) (lf 127556503011396) (lf 90673421238059478307651596)) (node (lf 15638012101) (lf 9372080992216517935150) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 1022425976460066828) (lf 1941731) (lf 1941731))) (node (node (lf 14027202705) (lf 3506539) (lf 990888684977258516) (lf 14027202705)) (node (lf 132503030849709) (lf 138547391594596) (lf 132503030849709) (lf 132503030849709)) (node (lf 13893165199) (lf 102261293006906) (lf 13893165199) (lf 13893165199)) (node (lf 132507057856721) (lf 1044959918455324698) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 102264984453258) (lf 11543830572) (lf 7969714100451206758426) (lf 102264984453258)) (node (lf 12013854871) (lf 112156897542174) (lf 12013854871) (lf 12013854871)) (node (lf 118211661586583) (lf 131956831289446) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089207) (lf 1044959920737026108) (lf 2089207) (lf 2089207))) (node (node (lf 88255274414894044227608580) (lf 1008908580172857402) (lf 127554087092256) (lf 88255274414894044227608580)) (node (lf 138551150149804) (lf 9371873825534146887724) (lf 138551150149804) (lf 138551150149804)) (node (lf 15101206689) (lf 126450683035732) (lf 15101206689) (lf 15101206689)) (node (lf 3514795) (lf 7010483400919983849484) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3260681) (lf 87970325725196) (lf 548869)) (node (lf 810742502000967812) (lf 1144016568860000314) (lf 96768029491236) (lf 810742502000967812)) (node (lf 69823216607263) (lf 94564711612460) (lf 69823216607263) (lf 69823216607263)) (node (lf 1013430876934635680) (lf 1135030259721961556) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1138699) (lf 3211591) (lf 90169483231246) (lf 1138699)) (node (lf 97318390292621) (lf 1144027563506122759) (lf 127556637229126) (lf 97318390292621)) (node (lf 5302231115) (lf 12080283700) (lf 5302231115) (lf 5302231115)) (node (lf 2056431) (lf 15234859020) (lf 2056431) (lf 2056431))) (node (node (lf 3422724115) (lf 3441009) (lf 7010609506107596963860) (lf 3422724115)) (node (lf 797232803100295312) (lf 1135033558861054054) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53331750412365) (lf 9371954898024021098554) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085498367919587504) (lf 1022418281220735008) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 102264984453258) (lf 963864887183458348) (lf 90170288537626) (lf 102264984453258)) (node (lf 1107989974287270054) (lf 113255738097694) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076770979996205891734) (lf 138554572243056) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528440164409) (lf 1022431477373730878) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1597575) (lf 3375389) (lf 990896381021896716) (lf 1597575)) (node (lf 7046766631) (lf 15033171973) (lf 103365233573926) (lf 7046766631)) (node (lf 55531042021443) (lf 117659421818926) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407277777095) (lf 1144031961552732246) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5167751181) (lf 3342673) (lf 990899679691046926) (lf 5167751181)) (node (lf 8707655931444491223180) (lf 138546787287047) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 1144013269855010868) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 1022405086275698708) (lf 7315693613) (lf 7315693613))) (node (node (lf 5704687637) (lf 3391869) (lf 990910675210141716) (lf 5704687637)) (node (lf 1466531) (lf 1008900880973791262) (lf 1466531) (lf 1466531)) (node (lf 132506252353743) (lf 13825114190) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023669) (lf 1130506871569350692) (lf 2023669) (lf 2023669))) (node (node (lf 18144022454287) (lf 95666572001326) (lf 990900780007997466) (lf 18144022454287)) (node (lf 136901614280857) (lf 1080981565829988382) (lf 136901614280857) (lf 136901614280857)) (node (lf 136903762043081) (lf 1135019264605634636) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531563521802424) (lf 124809335472216) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1613957) (lf 3260711) (lf 6493920524759159963662) (lf 1613957)) (node (lf 15637881001) (lf 16912523388) (lf 118759067680816) (lf 15637881001)) (node (lf 98531217821735768226848774) (lf 927837187461464110) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454227497) (lf 1080990361923141722) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 113811198713999) (lf 3391835) (lf 6936669407425293664276) (lf 113811198713999)) (node (lf 105015240155303) (lf 123154362794074) (lf 105015240155303) (lf 105015240155303)) (node (lf 121509793800333) (lf 12483067962) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927759) (lf 1022401787874983958) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214797335) (lf 98965106622494) (lf 7231844335302459260950) (lf 2214797335)) (node (lf 101716973740181) (lf 12482723870) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107603027) (lf 16912449620) (lf 6107603027) (lf 6107603027)) (node (lf 2007157) (lf 1022431475763118118) (lf 2007157) (lf 2007157))) (node (node (lf 53328528793625) (lf 12080701492) (lf 990888685782564896) (lf 53328528793625)) (node (lf 105015911276699) (lf 138546787418142) (lf 105015911276699) (lf 105015911276699)) (node (lf 138553499295948) (lf 1144027563506171982) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436586065690684) (lf 5682263784414951669772) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1106053) (lf 3178809) (lf 7231817309306648477710) (lf 1106053)) (node (lf 26941055131685) (lf 1035940073541779532) (lf 1044956072446328892) (lf 26941055131685)) (node (lf 5973286981) (lf 1116988373153300526) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 1022398488668962828) (lf 909421) (lf 909421))) (node (node (lf 5436088337) (lf 3359079) (lf 990879888884105236) (lf 5436088337)) (node (lf 26941189365801) (lf 1080987064931844192) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448523) (lf 1080966172667183162) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 792718203456716826) (lf 1974385) (lf 1974385))) (node (node (lf 12416458905) (lf 8926298142) (lf 990910675344359446) (lf 12416458905)) (node (lf 9002857885867424645268) (lf 819230) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419557713788950) (lf 15033204832) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147495) (lf 1022435875017654328) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476967587) (lf 1144013269854748677) (lf 7674737335355692335136) (lf 11476967587)) (node (lf 8389107765) (lf 113261241024556) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 9371981930616901648462) (lf 1843297) (lf 1843297)) (node (lf 17114783983) (lf 6936669403027247153164) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 548875) (lf 3244301) (lf 90169349013516) (lf 548875)) (node (lf 10846892702916925472774) (lf 13825064965) (lf 990895283120865316) (lf 10846892702916925472774)) (node (lf 17114325167) (lf 98967723868206) (lf 17114325167) (lf 17114325167)) (node (lf 1859779) (lf 139646433263700) (lf 1859779) (lf 1859779))) (node (node (lf 10403029131) (lf 3375437) (lf 7010555459613533536270) (lf 10403029131)) (node (lf 103915728511141) (lf 9060434004) (lf 127557308317776) (lf 103915728511141)) (node (lf 6107553867) (lf 12080414772) (lf 6107553867) (lf 6107553867)) (node (lf 1859755) (lf 1022399588314824718) (lf 1859755) (lf 1859755))) (node (node (lf 10403094675) (lf 3424627) (lf 990896381558767636) (lf 10403094675)) (node (lf 1080961229026295952) (lf 1144046255673950320) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 62127843434513) (lf 9372080998813587701818) (lf 62127843434513) (lf 62127843434513)) (node (lf 1085497268139327664) (lf 1022425977802244128) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1812111373) (lf 94566926286892) (lf 96767358402586) (lf 1812111373)) (node (lf 1107989973884518550) (lf 1135020364117164062) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 48934106603545) (lf 139654889193596) (lf 48934106603545) (lf 48934106603545)) (node (lf 13872496543863466033208) (lf 15235317828) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1335443) (lf 3408159) (lf 107761535320076) (lf 1335443)) (node (lf 3825606697) (lf 819205) (lf 127554489745446) (lf 3825606697)) (node (lf 55531042086981) (lf 126455514972206) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 9298239994716249522262) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 3490133) (lf 114358739402766) (lf 112711552868493)) (node (lf 1433647) (lf 1008923973201428566) (lf 1433647) (lf 1433647)) (node (lf 12249124497688531386380) (lf 1116991671688265780) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980517101) (lf 1022420479438716948) (lf 16980517101) (lf 16980517101))) (node (node (lf 810731505810817156) (lf 3506557) (lf 14765162516) (lf 810731505810817156)) (node (lf 1482805) (lf 11677319198) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 126457662455886) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007219) (lf 1022431475628900388) (lf 2007219) (lf 2007219))) (node (node (lf 34636831121423) (lf 1008901982968873006) (lf 118757591285786) (lf 34636831121423)) (node (lf 34638576115755) (lf 123151745499166) (lf 34638576115755) (lf 34638576115755)) (node (lf 1117015867454570696) (lf 1035940071327170636) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056315) (lf 127558584336488) (lf 2056315) (lf 2056315)))) (node (node (node (lf 581639) (lf 3457325) (lf 5682272792713718054926) (lf 581639)) (node (lf 3959808043) (lf 17046741118) (lf 103366441533496) (lf 3959808043)) (node (lf 127008023109831) (lf 9298086850338686091310) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487591464) (lf 1144046255204073562) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7600842263877932630150) (lf 3539291) (lf 7674539170375017906196) (lf 7600842263877932630150)) (node (lf 131404458762415) (lf 126452897726554) (lf 131404458762415) (lf 131404458762415)) (node (lf 8117504253868195217548) (lf 138550948364346) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449731119) (lf 1022420479572934678) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825410069) (lf 245767) (lf 87970996813846) (lf 3825410069)) (node (lf 134702859493557) (lf 1008908577555300382) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134419) (lf 14362116182) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 16845684774) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805772432) (lf 98961684070407) (lf 7010609512704666730528) (lf 10805772432)) (node (lf 9224227824150619963546) (lf 1135039055815114782) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16913244364) (lf 8855401038958056620110) (lf 16913244364) (lf 16913244364)) (node (lf 139104127525053) (lf 6936642381429482881036) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1646727) (lf 3359035) (lf 6051252710184853962766) (lf 1646727)) (node (lf 26941055082509) (lf 1144026464464650316) (lf 127556100358206) (lf 26941055082509)) (node (lf 7047159881) (lf 1116988373153382446) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 1022407284762116108) (lf 909387) (lf 909387))) (node (node (lf 11879456911) (lf 3506535) (lf 6936714443421567451156) (lf 11879456911)) (node (lf 62125695688721) (lf 126452763508836) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912858267791) (lf 963872580879171642) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129454063665) (lf 1022420479841370138) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269787) (lf 138547391594526) (lf 6493974574551758274586) (lf 1269787)) (node (lf 12819308711) (lf 16912449566) (lf 12819308711) (lf 12819308711)) (node (lf 119311441748119) (lf 138553498501216) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 16845832248) (lf 7986798679) (lf 7986798679))) (node (node (lf 1351717) (lf 12483338298) (lf 7969930276531855818784) (lf 1351717)) (node (lf 139100906021037) (lf 123156845821996) (lf 139100906021037) (lf 139100906021037)) (node (lf 193520556703776) (lf 9372081009808703979598) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162371) (lf 7969687071156861091852) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326223) (lf 7674638245168773726220) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 1089620) (lf 108862657576996) (lf 127005338427555)) (node (lf 13624713411) (lf 7896044228741662457902) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 1144046255204073556) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11476787339) (lf 3408207) (lf 96766553096206) (lf 11476787339)) (node (lf 130304812916909) (lf 126452763508820) (lf 15571058792) (lf 130304812916909)) (node (lf 13893214411) (lf 138550545711156) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023323630321834) (lf 1022425976594284558) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013723795) (lf 3408249) (lf 990899680093700116) (lf 12013723795)) (node (lf 3959840803) (lf 1144050653250650119) (lf 3959840803) (lf 3959840803)) (node (lf 101553901283135817486237712) (lf 13690945612) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958515) (lf 138003474546720) (lf 958515) (lf 958515))) (node (node (lf 4093911061) (lf 1144008872278605868) (lf 990895282449776666) (lf 4093911061)) (node (lf 1405189058262794264) (lf 123151745450014) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66526426865689) (lf 1117004865827668044) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905775456441) (lf 1044959921408114758) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1089541) (lf 3244321) (lf 990910674673270796) (lf 1089541)) (node (lf 11879653543) (lf 15436128358) (lf 990895283926171696) (lf 11879653543)) (node (lf 109964384813188) (lf 139649654702126) (lf 109964384813188) (lf 109964384813188)) (node (lf 9076870067985174806694) (lf 123152013983834) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918828891648401540) (lf 3424599) (lf 127552879132686) (lf 918828891648401540)) (node (lf 26941189316623) (lf 1080981567239487574) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 9372062981116543303732) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484269) (lf 1022425976996937748) (lf 16980484269) (lf 16980484269))) (node (node (lf 10256524826167014998022) (lf 3408255) (lf 7010456384819777716246) (lf 10256524826167014998022)) (node (lf 33538930286613) (lf 1116988373152940062) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855446076609906966728) (lf 139651802185806) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023603) (lf 15235055652) (lf 2023603) (lf 2023603))) (node (node (lf 34636696838159) (lf 1080959577006932014) (lf 7010501426313609642016) (lf 34636696838159)) (node (lf 94905178115550791936065562) (lf 139646433181726) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9150593986187843141784) (lf 9150621000632472748108) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1007675) (lf 16846225512) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1630343) (lf 3457327) (lf 7010438366023221690382) (lf 1630343)) (node (lf 11611234443) (lf 927853682484691020) (lf 104466221613116) (lf 11611234443)) (node (lf 8486466157489772093574) (lf 1116988373153251374) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136905372803273) (lf 8855473106447699329120) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1140973581) (lf 3473761) (lf 84672327663636) (lf 1140973581)) (node (lf 105015105904783) (lf 138547525812314) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898083468) (lf 9298077849736501100602) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194287) (lf 1022435872735952918) (lf 16175194287) (lf 16175194287))) (node (node (lf 5973155865) (lf 113258757996574) (lf 101165136543766) (lf 5973155865)) (node (lf 134702859460773) (lf 1135009369000722462) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308436063486623812) (lf 139652339056726) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852564565) (lf 1022431476434206768) (lf 7852564565) (lf 7852564565))) (node (node (lf 123156108083344) (lf 98964972798004) (lf 103364830920736) (lf 123156108083344)) (node (lf 33539064504365) (lf 1144052852273938462) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114603727) (lf 1035941170838716494) (lf 17114603727) (lf 17114603727)) (node (lf 1139548160517701820) (lf 7969660049559096819724) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1646725) (lf 3506491) (lf 7231844330904412749838) (lf 1646725)) (node (lf 33538124849165) (lf 113258758045774) (lf 990910678431367236) (lf 33538124849165)) (node (lf 15638012103) (lf 9372026949020989390894) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 1022420478901846028) (lf 614443) (lf 614443))) (node (node (lf 14026940557) (lf 3359083) (lf 90169885884436) (lf 14026940557)) (node (lf 11216124826914795094032) (lf 131950455947364) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 13893198023) (lf 9298122885732774887482) (lf 13893198023) (lf 13893198023)) (node (lf 132507192074449) (lf 1022435873004388378) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 50029859659795) (lf 783720902088310828) (lf 7231844337501482516506) (lf 50029859659795)) (node (lf 16577405079) (lf 963882476215304222) (lf 16577405079) (lf 16577405079)) (node (lf 119311441649815) (lf 16643981412) (lf 119311441649815) (lf 119311441649815)) (node (lf 2040055) (lf 1022435875286089788) (lf 2040055) (lf 2040055))) (node (node (lf 55528894341157) (lf 102263507550266) (lf 118757993938976) (lf 55528894341157)) (node (lf 138551150198964) (lf 138550008840236) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101304993) (lf 1117010363385823316) (lf 15101304993) (lf 15101304993)) (node (lf 3326211) (lf 6051252709085342334988) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3211543) (lf 7010609501709550452748) (lf 1597573)) (node (lf 1384489) (lf 737285) (lf 6789194543922755797030) (lf 1384489)) (node (lf 14161633475) (lf 9297996778346138517550) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 117654455795798) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7453250302387237781643) (lf 3178833) (lf 103363622961166) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 136348368306260) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197963) (lf 98962086985780) (lf 13893197963) (lf 13893197963)) (node (lf 7584194637) (lf 15234875406) (lf 7584194637) (lf 7584194637))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 108861583835156) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 1144052852877934716) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573325) (lf 131955086458956) (lf 123709085573325) (lf 123709085573325)) (node (lf 811091) (lf 1022408385884373028) (lf 811091) (lf 811091))) (node (node (lf 1279055281669750804) (lf 11677319175) (lf 104463939911706) (lf 1279055281669750804)) (node (lf 16711622837) (lf 138546787287070) (lf 16711622837) (lf 16711622837)) (node (lf 103972048106303450790821912) (lf 9371909871923351961676) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905641107641) (lf 124809335406672) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 565253) (lf 3309861) (lf 127552744914956) (lf 565253)) (node (lf 12416524453) (lf 16107044871) (lf 107763951239216) (lf 12416524453)) (node (lf 56630687948871) (lf 9150503890549486485550) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 131948912345178) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 43433863667727) (lf 3211609) (lf 7969669061156398088212) (lf 43433863667727)) (node (lf 91277957943850287122169894) (lf 1135024762768031830) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 12482936890) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523751535) (lf 124809334915092) (lf 8523751535) (lf 8523751535))) (node (node (lf 14429642899) (lf 3539327) (lf 6493974572352735019030) (lf 14429642899)) (node (lf 93091568025198314593337364) (lf 98962086723614) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855446076609906933904) (lf 819284) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1859795) (lf 1130506871703568422) (lf 1859795) (lf 1859795))) (node (node (lf 1318945) (lf 1135002772535476270) (lf 6936768493214165762080) (lf 1318945)) (node (lf 105016045559963) (lf 1144037459110920222) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558312547386998810) (lf 113255738146894) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2072701) (lf 6493893502061884063756) (lf 2072701) (lf 2072701)))) (node (node (node (lf 204817) (lf 3309873) (lf 82472901722126) (lf 204817)) (node (lf 12550758563) (lf 112159246467148) (lf 990906279847919676) (lf 12550758563)) (node (lf 5436416071) (lf 9150548926545760272430) (lf 5436416071) (lf 5436416071)) (node (lf 1080992019110232232) (lf 9298240003512342544486) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 2214731789) (lf 3391845) (lf 7010483405318030360596) (lf 2214731789)) (node (lf 8781442908838841073806) (lf 123154228609120) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364581849158054887438) (lf 9298086856935755857978) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718415) (lf 16845553686) (lf 17114718415) (lf 17114718415))) (node (node (lf 14563877015) (lf 9060433950) (lf 990896381692985366) (lf 14563877015)) (node (lf 9002857885867424759972) (lf 688158) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 16107044954) (lf 1761367) (lf 1761367)) (node (lf 16712114357) (lf 15235153968) (lf 16712114357) (lf 16712114357))) (node (node (lf 2885984291) (lf 1080962875541815348) (lf 8560145022098342395936) (lf 2885984291)) (node (lf 68723570860077) (lf 9371756731943835041836) (lf 68723570860077) (lf 68723570860077)) (node (lf 17047486678) (lf 1144027563506221134) (lf 17047486678) (lf 17047486678)) (node (lf 14093884496544902529086) (lf 5903633720499123699724) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1384601) (lf 3195205) (lf 87970459942926) (lf 1384601)) (node (lf 90673421238057828838834188) (lf 1080977169192976462) (lf 8560226107782356140102) (lf 90673421238057828838834188)) (node (lf 14564335817) (lf 102266661453876) (lf 14564335817) (lf 14564335817)) (node (lf 2056429) (lf 1022431474018287628) (lf 2056429) (lf 2056429))) (node (node (lf 7674638256168252850316) (lf 3539307) (lf 96766955749396) (lf 7674638256168252850316)) (node (lf 132503030849705) (lf 139646903238756) (lf 132503030849705) (lf 132503030849705)) (node (lf 16040714383) (lf 1080966172667232314) (lf 16040714383) (lf 16040714383)) (node (lf 132507057856689) (lf 15234973722) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403070090) (lf 918828890909671468) (lf 990879889286758426) (lf 10403070090)) (node (lf 12819161239) (lf 1080976068271767582) (lf 12819161239) (lf 12819161239)) (node (lf 16577650887) (lf 136354877866086) (lf 16577650887) (lf 16577650887)) (node (lf 16577781975) (lf 1130531062436134972) (lf 16577781975) (lf 16577781975))) (node (node (lf 99517413499043) (lf 102263507681338) (lf 6789194542823244169252) (lf 99517413499043)) (node (lf 1564735) (lf 1080958476085788716) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 136347495645268) (lf 123709890961617) (lf 123709890961617)) (node (lf 3383707) (lf 7674566187574735667212) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155655) (lf 3293449) (lf 6493992581253686394892) (lf 155655)) (node (lf 810742502202318980) (lf 13690830853) (lf 990893084097576996) (lf 810742502202318980)) (node (lf 12819325103) (lf 9371954890327439704108) (lf 12819325103) (lf 12819325103)) (node (lf 827491) (lf 126450683117652) (lf 827491) (lf 827491))) (node (node (lf 1006739467) (lf 3260743) (lf 7674593210272011567118) (lf 1006739467)) (node (lf 103915460059301) (lf 117656670355540) (lf 8560262142076933308496) (lf 103915460059301)) (node (lf 5167996995) (lf 117659824472116) (lf 5167996995) (lf 5167996995)) (node (lf 1958091) (lf 16845471756) (lf 1958091) (lf 1958091))) (node (node (lf 1812127763) (lf 3457393) (lf 990895282047123476) (lf 1812127763)) (node (lf 1080961229026328744) (lf 1135033558995271782) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 62127843434573) (lf 1135009369001066554) (lf 62127843434573) (lf 62127843434573)) (node (lf 8892402629997261095088) (lf 1022420480244023328) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214813717) (lf 94566926204972) (lf 990883187821690906) (lf 2214813717)) (node (lf 1107989974287270038) (lf 1008919572671741982) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1777753) (lf 139654083887216) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 16845881406) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1204363) (lf 3490077) (lf 8560145011103226118156) (lf 1204363)) (node (lf 3288670245) (lf 15033475168) (lf 990896382766727206) (lf 3288670245)) (node (lf 46734412161093) (lf 11677679662) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 8855446079352376918102) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000834017446539126980612) (lf 3375445) (lf 107761669537806) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 139646903238740) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 9298122882434240004148) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 1022407285298987028) (lf 8389501005) (lf 8389501005))) (node (node (lf 83418980840614172431630340) (lf 3416479) (lf 8560262109091584475156) (lf 83418980840614172431630340)) (node (lf 1466515) (lf 1080958476085461022) (lf 1466515) (lf 1466515)) (node (lf 132505178595473) (lf 13825163342) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056437) (lf 1022424878559035428) (lf 2056437) (lf 2056437))) (node (node (lf 34636831121435) (lf 963865986695086126) (lf 990906277566218266) (lf 34636831121435)) (node (lf 1116994424494424216) (lf 1117010363385823262) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136903762043033) (lf 1144026463994593356) (lf 136903762043033) (lf 136903762043033)) (node (lf 9187586568371679461560) (lf 1044959922616074328) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 122887) (lf 3309863) (lf 990873291411587086) (lf 122887)) (node (lf 1400875) (lf 16912449543) (lf 1044956071641022512) (lf 1400875)) (node (lf 118211393167559) (lf 8486430111093989425198) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500738633) (lf 1117019159478976602) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 113811198697611) (lf 3440987) (lf 7010456383720266088468) (lf 113811198697611)) (node (lf 97318524477583) (lf 8926298202) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 126456320278586) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927727) (lf 1022405086409916438) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825410071) (lf 102263507337246) (lf 7305631311597431685142) (lf 3825410071)) (node (lf 103915996995733) (lf 102260219002910) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107619411) (lf 17046683732) (lf 6107619411) (lf 6107619411)) (node (lf 8389599349) (lf 1022435873809694758) (lf 8389599349) (lf 8389599349))) (node (node (lf 6509830169) (lf 918833288956182580) (lf 96767761055776) (lf 6509830169)) (node (lf 105015911211163) (lf 1080990361923141662) (lf 105015911211163) (lf 105015911211163)) (node (lf 15034196172) (lf 963883575995449422) (lf 15034196172) (lf 15034196172)) (node (lf 14020088513050675347516) (lf 5903624713299868942348) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1187975) (lf 3227961) (lf 7969687072256372719630) (lf 1187975)) (node (lf 26941055131661) (lf 1080976069681348684) (lf 14765490236) (lf 26941055131661)) (node (lf 7047028805) (lf 1144009971320176686) (lf 7047028805) (lf 7047028805)) (node (lf 893027) (lf 1022399588180606988) (lf 893027) (lf 893027))) (node (node (lf 5436219409) (lf 3408231) (lf 8560009907512451268628) (lf 5436219409)) (node (lf 26941189365777) (lf 1117015861816655968) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912858300559) (lf 1116994970223018042) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856913489) (lf 1022413882771505178) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14563942553) (lf 9060515870) (lf 14765178902) (lf 14563942553)) (node (lf 12819308723) (lf 15435874334) (lf 12819308723) (lf 12819308723)) (node (lf 103367511405016791359471638) (lf 126458870415456) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147479) (lf 124809335210040) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013838499) (lf 1144013270325116980) (lf 7969885240535582031904) (lf 12013838499)) (node (lf 8389107757) (lf 11543412780) (lf 8389107757) (lf 8389107757)) (node (lf 53332287299617) (lf 9298239990318203011150) (lf 53332287299617) (lf 53332287299617)) (node (lf 17114783935) (lf 7010456379322219577356) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 286739) (lf 3162383) (lf 990883186882166796) (lf 286739)) (node (lf 88859811084653856798556166) (lf 13825515598) (lf 103365099356196) (lf 88859811084653856798556166)) (node (lf 139650796044462) (lf 9297969756748374245422) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859747) (lf 1117019159478976596) (lf 1859747) (lf 1859747))) (node (node (lf 11476770955) (lf 3440973) (lf 7674638246268285353998) (lf 11476770955)) (node (lf 97318390243469) (lf 123154228576340) (lf 1044956074325377112) (lf 97318390243469)) (node (lf 5302214667) (lf 126455917625396) (lf 5302214667) (lf 5302214667)) (node (lf 2056395) (lf 1022401787338113038) (lf 2056395) (lf 2056395))) (node (node (lf 12013707411) (lf 3506547) (lf 8560145015501272629268) (lf 12013707411)) (node (lf 1080961228892078224) (lf 1144046255204073479) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62128917192781) (lf 113263388508236) (lf 62128917192781) (lf 62128917192781)) (node (lf 974965) (lf 1022431475360464928) (lf 974965) (lf 974965))) (node (node (lf 4093861909) (lf 1035922481221517356) (lf 990893083426488346) (lf 4093861909)) (node (lf 1515577) (lf 1144027563506122782) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 927853680135880780) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643491687329514818043960) (lf 16845930564) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1597587) (lf 3490079) (lf 990900779068473356) (lf 1597587)) (node (lf 7046832169) (lf 1089636) (lf 990893084902883376) (lf 7046832169)) (node (lf 97926090784102505085681668) (lf 131953073193006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805189808295) (lf 9372026971011221946454) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 774698310208405636) (lf 3539285) (lf 990910674807488526) (lf 774698310208405636)) (node (lf 26941189349415) (lf 1008923973335646294) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124496039062568972) (lf 1144013269855141940) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177933) (lf 1022421578950361108) (lf 16175177933) (lf 16175177933))) (node (node (lf 98966046916740) (lf 3539325) (lf 127553281785876) (lf 98966046916740)) (node (lf 31339638579237) (lf 95663149137950) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178579089) (lf 131955220676686) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056439) (lf 1022435873675477028) (lf 2056439) (lf 2056439))) (node (node (lf 17044242358287) (lf 1008901983103090734) (lf 1044956070164627482) (lf 17044242358287)) (node (lf 94905178124558541550665770) (lf 6711623710) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008925627905540248) (lf 1080976068271964236) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1024123) (lf 1859804) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1171591) (lf 3506477) (lf 5903633721598635327502) (lf 1171591)) (node (lf 11745468587) (lf 17046683655) (lf 114361557975096) (lf 11745468587)) (node (lf 7896134315035445444742) (lf 9371873826633658515502) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751488355205353373736) (lf 1144052852273938522) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 927837190414786694) (lf 3318163) (lf 7969687075554907602964) (lf 927837190414786694)) (node (lf 131403519221903) (lf 131950321729626) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707800064226900869260) (lf 139650460008506) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194343) (lf 1022424877619511318) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972893717) (lf 1105950) (lf 7010555464011580047382) (lf 5972893717)) (node (lf 101716973625493) (lf 102261292744734) (lf 101716973625493) (lf 101716973625493)) (node (lf 117661905731730) (lf 131955757547606) (lf 117661905731730) (lf 117661905731730)) (node (lf 8389566565) (lf 1022418282294476848) (lf 8389566565) (lf 8389566565))) (node (node (lf 123156108083344) (lf 963869285229969460) (lf 7674692299359418548256) (lf 123156108083344)) (node (lf 9224218816401005428890) (lf 1144046255204073502) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138553499295948) (lf 9150548944137946316878) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548161054703836) (lf 7010429357724455305228) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1187973) (lf 3391803) (lf 6493974567954688507918) (lf 1187973)) (node (lf 33538393350157) (lf 1144026464598868044) (lf 7674737355146901635140) (lf 33538393350157)) (node (lf 13490512069) (lf 9150620984139798331438) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 1022408384273760268) (lf 909355) (lf 909355))) (node (node (lf 14026940559) (lf 3211625) (lf 7010501419716539875348) (lf 14026940559)) (node (lf 62125695672361) (lf 126452897726564) (lf 62125695672361) (lf 62125695672361)) (node (lf 16040730831) (lf 963872581550260282) (lf 16040730831) (lf 16040730831)) (node (lf 13577312605488510992464) (lf 1130507970409906202) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3959676955) (lf 138546786844679) (lf 6789122479731647971354) (lf 3959676955)) (node (lf 12819308695) (lf 17046683678) (lf 12819308695) (lf 12819308695)) (node (lf 14564384967) (lf 139653010145376) (lf 14564384967) (lf 14564384967)) (node (lf 17114800375) (lf 1022425979681292348) (lf 17114800375) (lf 17114800375))) (node (node (lf 55528894275619) (lf 12483354682) (lf 990906277968871456) (lf 55528894275619)) (node (lf 139100905971885) (lf 11543543852) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401054597152) (lf 117654455763028) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195139) (lf 990876589812301836) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 990888684440387596) (lf 1138821)) (node (lf 15503515811) (lf 688135) (lf 114360215797796) (lf 15503515811)) (node (lf 14161584323) (lf 8486340039101441851438) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 1135043453861691476) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13624270987) (lf 3440975) (lf 101164599672846) (lf 13624270987)) (node (lf 130304007577741) (lf 126450682986503) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980291) (lf 139650057355316) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 936826794463068174) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 3424633) (lf 8560172037099036901396) (lf 14161207443)) (node (lf 3959840787) (lf 1144052852273938437) (lf 3959840787) (lf 3959840787)) (node (lf 101553901350691461298454544) (lf 123158993305676) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974947) (lf 1044959918857977888) (lf 974947) (lf 974947))) (node (node (lf 4093911053) (lf 810743599364210734) (lf 103364428267546) (lf 4093911053)) (node (lf 11511308765289616048152) (lf 126450682986526) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769417) (lf 1135019264605585484) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775325369) (lf 15235334214) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 106501) (lf 3178789) (lf 118756651761676) (lf 106501)) (node (lf 12416524455) (lf 15436144742) (lf 103365904662576) (lf 12416524455)) (node (lf 112163408068740) (lf 7600977388355065577518) (lf 112163408068740) (lf 112163408068740)) (node (lf 1908841) (lf 1135030259721961562) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3473751) (lf 5682272796012252938260) (lf 1171471)) (node (lf 34637904994319) (lf 1080981567373705302) (lf 34637904994319) (lf 34637904994319)) (node (lf 112713566560397) (lf 9372080995515052818484) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 936830092997951508) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517438318590189256710) (lf 3441023) (lf 7231817313704694988822) (lf 84023517438318590189256710)) (node (lf 31339638464533) (lf 837768490630152222) (lf 31339638464533) (lf 31339638464533)) (node (lf 8265082710607389065360) (lf 14362001492) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056419) (lf 16845668388) (lf 2056419) (lf 2056419))) (node (node (lf 10551816850933027127310) (lf 1080959575597105159) (lf 990882088712699936) (lf 10551816850933027127310)) (node (lf 94905178124557991190806554) (lf 123152013983774) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117015867454455960) (lf 9298194953222417596492) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2072827) (lf 5682236762817187397644) (lf 2072827) (lf 2072827)))) (node (node (node (lf 139271) (lf 3178801) (lf 7231799294908138962958) (lf 139271)) (node (lf 11745452195) (lf 112159112200268) (lf 990899682778054716) (lf 11745452195)) (node (lf 8486466157489704943750) (lf 1135002771931168814) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803241) (lf 9372026976508780085344) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2214731791) (lf 3490145) (lf 6051252713483388846100) (lf 2214731791)) (node (lf 105015105872015) (lf 139646903238746) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 927843783457488954) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 124809334931478) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893333) (lf 8926167070) (lf 7674692293861860409366) (lf 10268893333)) (node (lf 134702859460757) (lf 1144016568389681182) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308436063486623764) (lf 15033172058) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852564533) (lf 1022435874480783408) (lf 7852564533) (lf 7852564533))) (node (node (lf 123156108083344) (lf 98962757812231) (lf 7231979448788838760480) (lf 123156108083344)) (node (lf 4094124085) (lf 95669054717996) (lf 4094124085) (lf 4094124085)) (node (lf 17114521807) (lf 1080977167783510094) (lf 17114521807) (lf 17114521807)) (node (lf 9335178535360133824700) (lf 990873291277369356) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1253521) (lf 3522875) (lf 7674566188674247294990) (lf 1253521)) (node (lf 90671650296583557193433100) (lf 963883579015348302) (lf 8560262135479863541828) (lf 90671650296583557193433100)) (node (lf 14027399365) (lf 9298276001523035996206) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 1022421578413490188) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879587985) (lf 3391851) (lf 990883187419037716) (lf 11879587985)) (node (lf 11216124826914660876304) (lf 136348368306276) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 13893197967) (lf 9371909862027747311674) (lf 13893197967) (lf 13893197967)) (node (lf 132507192074417) (lf 124809334964250) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 50029859659787) (lf 810742499852582956) (lf 7305631313796454940698) (lf 50029859659787)) (node (lf 12819259559) (lf 112156226453534) (lf 12819259559) (lf 12819259559)) (node (lf 14430134471) (lf 16912449636) (lf 14430134471) (lf 14430134471)) (node (lf 17114783975) (lf 124809335242812) (lf 17114783975) (lf 17114783975))) (node (node (lf 88253503491431971867082756) (lf 102263507599418) (lf 1044956070567280672) (lf 88253503491431971867082756)) (node (lf 138551150198956) (lf 139649520484396) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101272273) (lf 1135024762163740756) (lf 15101272273) (lf 15101272273)) (node (lf 3416479) (lf 6493974566855176880140) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 3227927) (lf 990895281510252556) (lf 1138823)) (node (lf 2751782949) (lf 1089626) (lf 990888686185218086) (lf 2751782949)) (node (lf 8338874188302428700867) (lf 112161863598126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 1035945568885227606) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155085) (lf 3211601) (lf 7969849201842958352398) (lf 1155085)) (node (lf 130304812884109) (lf 136347495596039) (lf 130304812884109) (lf 130304812884109)) (node (lf 927853687049044106) (lf 98962758074420) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194605) (lf 16845488142) (lf 7584194605) (lf 7584194605))) (node (node (lf 1220629) (lf 3187075) (lf 990906277163565076) (lf 1220629)) (node (lf 12148170915) (lf 11543085086) (lf 12148170915) (lf 12148170915)) (node (lf 132505178595533) (lf 136353133035596) (lf 132505178595533) (lf 132505178595533)) (node (lf 811059) (lf 1022413883442593828) (lf 811059) (lf 811059))) (node (node (lf 1279055281669750796) (lf 11678048302) (lf 7969876230037792391194) (lf 1279055281669750796)) (node (lf 16711622825) (lf 139646433132574) (lf 16711622825) (lf 16711622825)) (node (lf 103972048137830297584074776) (lf 1008918473160212556) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136904835801273) (lf 1044959922079203408) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1155205) (lf 3162407) (lf 5534689832924518449166) (lf 1155205)) (node (lf 15637749925) (lf 16643981317) (lf 108863462883376) (lf 15637749925)) (node (lf 98530627489893313900199942) (lf 9371864819434403758126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 136347495727194) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81604190059559036492267526) (lf 3227993) (lf 990874391325884436) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169870) (lf 1135024762902249558) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960662733) (lf 117660227125306) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584211023) (lf 1044959918052671508) (lf 7584211023) (lf 7584211023))) (node (node (lf 963853893275631750) (lf 98964972404743) (lf 6789122477532624715798) (lf 963853893275631750)) (node (lf 93091568025196665124454420) (lf 1080962874132037662) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8855446076609772716176) (lf 15435874388) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1859763) (lf 1022424878693253158) (lf 1859763) (lf 1859763))) (node (node (lf 2214846489) (lf 1144009971790233646) (lf 7010555469509138186272) (lf 2214846489)) (node (lf 103916399648939) (lf 126450683117598) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696388194831515674) (lf 1080977167783460942) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756268) (lf 7674485122781442850828) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 335889) (lf 3309875) (lf 5903651735997144842254) (lf 335889)) (node (lf 12550758539) (lf 1008918475777507404) (lf 114361826410556) (lf 12550758539)) (node (lf 5973286983) (lf 9298122879135705120814) (lf 5973286983) (lf 5973286983)) (node (lf 1117020816129196200) (lf 9298276032309361573990) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3288473613) (lf 3424613) (lf 7231844334202947633172) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 123154362826848) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920481182758551566) (lf 9371873833230728282170) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114718383) (lf 1022405086678351898) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805780629) (lf 123154228576286) (lf 104463671476246) (lf 10805780629)) (node (lf 9002857885867424759956) (lf 14362001438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587207) (lf 16643981402) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549813) (lf 16845766704) (lf 16980549813) (lf 16980549813))) (node (node (lf 3422855203) (lf 1116991672560844852) (lf 104464342564896) (lf 3422855203)) (node (lf 8389107771) (lf 102266124582956) (lf 8389107771) (lf 8389107771)) (node (lf 17047486670) (lf 1008919572940324942) (lf 17047486670) (lf 17047486670)) (node (lf 1720444884832141374) (lf 990874390789013516) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1646745) (lf 3227973) (lf 6125057700878335901710) (lf 1646745)) (node (lf 90673421238059478307602444) (lf 1080977169327194190) (lf 114362497499206) (lf 90673421238059478307602444)) (node (lf 15638077641) (lf 9371783757939645825076) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 1022435872064864268) (lf 1941707) (lf 1941707))) (node (node (lf 1204243) (lf 3285391) (lf 7969822183543728963604) (lf 1204243)) (node (lf 132503030849681) (lf 139647037456484) (lf 132503030849681) (lf 132503030849681)) (node (lf 8781587041621250719886) (lf 1116994970223067194) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057660081) (lf 1022407286104293408) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12483518610) (lf 927836090164428844) (lf 8560009910810986151962) (lf 12483518610)) (node (lf 16577454247) (lf 1117004865827602462) (lf 16577454247) (lf 16577454247)) (node (lf 14430036119) (lf 138553901154406) (lf 14430036119) (lf 14430036119)) (node (lf 2023655) (lf 15235252284) (lf 2023655) (lf 2023655))) (node (node (lf 6641602578041397330052) (lf 1080966174076698682) (lf 7674638258362913259556) (lf 6641602578041397330052)) (node (lf 34638576082975) (lf 1116987273641623596) (lf 34638576082975) (lf 34638576082975)) (node (lf 123709890961569) (lf 138546787336276) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178761) (lf 7969714092754625363980) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155659) (lf 3326217) (lf 6789140486433576091660) (lf 155659)) (node (lf 1368103) (lf 13691297868) (lf 8560118002699601379364) (lf 1368103)) (node (lf 17114325179) (lf 9298239971626505338924) (lf 17114325179) (lf 17114325179)) (node (lf 843875) (lf 131948912345172) (lf 843875) (lf 843875))) (node (node (lf 1812062219) (lf 3293511) (lf 990883187016384526) (lf 1812062219)) (node (lf 95119232770189) (lf 117653516222471) (lf 118761215164496) (lf 95119232770189)) (node (lf 6107537483) (lf 12080332852) (lf 6107537483) (lf 6107537483)) (node (lf 1958059) (lf 666610816820346894) (lf 1958059) (lf 1958059))) (node (node (lf 3422740499) (lf 3482023) (lf 103364025614356) (lf 3422740499)) (node (lf 8855234388183685070992) (lf 1144040757645852679) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53331750412361) (lf 1144016568390025274) (lf 53331750412361) (lf 53331750412361)) (node (lf 1085498367919390896) (lf 1022421579755667488) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214813709) (lf 1008900883457245228) (lf 91269800181786) (lf 2214813709)) (node (lf 1107986675349635222) (lf 113256409186334) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 53332287348821) (lf 138555109113976) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496543863466164312) (lf 1022425980218163268) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1335435) (lf 3522845) (lf 104463000387596) (lf 1335435)) (node (lf 3825541157) (lf 15033171975) (lf 114360350015526) (lf 3825541157)) (node (lf 55530505183301) (lf 123156980039726) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288199) (lf 1035945568885309526) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 95117487743115) (lf 3391829) (lf 990900779202691086) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 139647037456468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531386436) (lf 1144013269855060020) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389500973) (lf 1022413882368851988) (lf 8389500973) (lf 8389500973))) (node (node (lf 810731505810817156) (lf 3441021) (lf 118757188632596) (lf 810731505810817156)) (node (lf 12550824099) (lf 1116987273641295902) (lf 12550824099) (lf 12550824099)) (node (lf 132505178579145) (lf 123159127523406) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007267) (lf 1130511269615927332) (lf 2007267) (lf 2007267))) (node (node (lf 18144022421519) (lf 963865986829303854) (lf 114359544709146) (lf 18144022421519)) (node (lf 1531963) (lf 1135024762163740702) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 1008918473428697164) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531562716496056) (lf 15235481688) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 188423) (lf 3375405) (lf 8559955861018387841038) (lf 188423)) (node (lf 3154485291) (lf 16912539772) (lf 14765391920) (lf 3154485291)) (node (lf 118211393151171) (lf 8855364992568851546158) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500738601) (lf 1135033558256894042) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 783705509597364358) (lf 3473755) (lf 7231817312605183361044) (lf 783705509597364358)) (node (lf 131403519221927) (lf 9060515930) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629901) (lf 131953878499386) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735119) (lf 1022408384944848918) (lf 8523735119) (lf 8523735119))) (node (node (lf 5972893719) (lf 245765) (lf 7969714098252183502870) (lf 5972893719)) (node (lf 103916265447589) (lf 963872580610506782) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586627) (lf 14362034262) (lf 6107586627) (lf 6107586627)) (node (lf 8121131109) (lf 1044959919260631078) (lf 8121131109) (lf 8121131109))) (node (node (lf 6509830161) (lf 927840488210939956) (lf 7969822190140798730272) (lf 6509830161)) (node (lf 9224227824150620029098) (lf 1117019159478976542) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16913268957) (lf 963883576666538062) (lf 16913268957) (lf 16913268957)) (node (lf 1711436585663037500) (lf 6051198665889813790732) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1253511) (lf 3277113) (lf 990876589946519566) (lf 1253511)) (node (lf 24741897609229) (lf 1117004866700378188) (lf 127555966140476) (lf 24741897609229)) (node (lf 5973352521) (lf 8855446057362144362542) (lf 5973352521) (lf 5973352521)) (node (lf 893003) (lf 1022401787203895308) (lf 893003) (lf 893003))) (node (node (lf 9731956877) (lf 3424615) (lf 87970862596116) (lf 9731956877)) (node (lf 62125695688749) (lf 1135030260460388448) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027448519) (lf 1135009369000935482) (lf 14027448519) (lf 14027448519)) (node (lf 62129856716849) (lf 1022418280818081818) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14564139161) (lf 136348368306206) (lf 127553416003606) (lf 14564139161)) (node (lf 12416606375) (lf 16107044894) (lf 12416606375) (lf 12416606375)) (node (lf 12618104419007622332438) (lf 131956428636256) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800679) (lf 1044959920468590648) (lf 8523800679) (lf 8523800679))) (node (node (lf 11476983971) (lf 1144013269854748679) (lf 990900780410650656) (lf 11476983971)) (node (lf 103916399665325) (lf 117659287601196) (lf 103916399665325) (lf 103916399665325)) (node (lf 193520556769360) (lf 9372026966613175435342) (lf 193520556769360) (lf 193520556769360)) (node (lf 17114718399) (lf 7305604284502109274124) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 548883) (lf 3244303) (lf 91268860657676) (lf 548883)) (node (lf 10847144904496058220550) (lf 13825064967) (lf 104464611000356) (lf 10847144904496058220550)) (node (lf 4765294659) (lf 102266258800686) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1135033558256894036) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13624254603) (lf 3457357) (lf 7969786151448175050766) (lf 13624254603)) (node (lf 130304007577765) (lf 123154362794068) (lf 14765719640) (lf 130304007577765)) (node (lf 6107521091) (lf 131953475846196) (lf 6107521091) (lf 6107521091)) (node (lf 2056363) (lf 1022405085873045518) (lf 2056363) (lf 2056363))) (node (node (lf 14161191059) (lf 3252619) (lf 104463537258516) (lf 14161191059)) (node (lf 1466419) (lf 1135043454465704056) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 13690896460) (lf 62128917192721) (lf 62128917192721)) (node (lf 958563) (lf 1022435873407041568) (lf 958563) (lf 958563))) (node (node (lf 4093861901) (lf 1116987274514333740) (lf 101165404979226) (lf 4093861901)) (node (lf 1405154423310975000) (lf 117653516222494) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 66526963769429) (lf 9298086866831360507980) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496542763149099064) (lf 1022431477910601798) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1597603) (lf 3522847) (lf 990906276626694156) (lf 1597603)) (node (lf 7046897705) (lf 819207) (lf 8560118009296671146032) (lf 7046897705)) (node (lf 97926681079912863791333380) (lf 136351119769646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 9298276023513268551766) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 918813498284261508) (lf 3359063) (lf 118756785979406) (lf 918813498284261508)) (node (lf 26941189349391) (lf 117656670470230) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124497688531337228) (lf 9298239976024551850036) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175177901) (lf 1022424877485293588) (lf 16175177901) (lf 16175177901))) (node (node (lf 98966248267908) (lf 3359103) (lf 5903651740395191353366) (lf 98966248267908)) (node (lf 31339638579221) (lf 95664222879774) (lf 31339638579221) (lf 31339638579221)) (node (lf 132506252353737) (lf 136353267253326) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023651) (lf 124809335046180) (lf 2023651) (lf 2023651))) (node (node (lf 34636696870935) (lf 95666437914670) (lf 14765211674) (lf 34636696870935)) (node (lf 94905178124558541550665754) (lf 126450683035678) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867454570648) (lf 1117004865827799116) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1040507) (lf 2056412) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1237127) (lf 3522861) (lf 6493929531958414721038) (lf 1237127)) (node (lf 11611234467) (lf 17046757502) (lf 1044956072177893432) (lf 11611234467)) (node (lf 8486430125394151096454) (lf 95663552102446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 1035951066443448416) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 927837190347636870) (lf 3375457) (lf 990876590349172756) (lf 927837190347636870)) (node (lf 105015105904807) (lf 136348368306266) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854109071898132620) (lf 918836584202731578) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114734831) (lf 1022425977131155478) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825475609) (lf 112159112134686) (lf 96767089967126) (lf 3825475609)) (node (lf 134702591025301) (lf 1080966172666970142) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972369477) (lf 136353804124246) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566549) (lf 1022424879364341808) (lf 8389566549) (lf 8389566549))) (node (node (lf 15033704600) (lf 98964972716084) (lf 990895282852429856) (lf 15033704600)) (node (lf 9224227823600260169882) (lf 1135043453861691422) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101255887) (lf 9371909873022863589454) (lf 15101255887) (lf 15101255887)) (node (lf 1139548161054703804) (lf 7231790286609372577804) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1253509) (lf 3440955) (lf 6936696425724523053070) (lf 1253509)) (node (lf 59927477755949) (lf 113258623828046) (lf 7969930296323065118788) (lf 59927477755949)) (node (lf 14027399367) (lf 9298194936729743179822) (lf 14027399367) (lf 14027399367)) (node (lf 811083) (lf 1022413881831981068) (lf 811083) (lf 811083))) (node (node (lf 10805715085) (lf 3309929) (lf 7231862348601457147924) (lf 10805715085)) (node (lf 62125695672337) (lf 131950321729636) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027448463) (lf 8855401027962940342330) (lf 14027448463) (lf 14027448463)) (node (lf 13577312605488510992432) (lf 1022425977399590938) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6107160603) (lf 138547525812254) (lf 6936696432321592819738) (lf 6107160603)) (node (lf 16577454265) (lf 927853678659469342) (lf 16577454265) (lf 16577454265)) (node (lf 16577667287) (lf 15435874404) (lf 16577667287) (lf 16577667287)) (node (lf 16712130791) (lf 1130512370738184252) (lf 16712130791) (lf 16712130791))) (node (node (lf 55528357437477) (lf 918836587491065914) (lf 114359947362336) (lf 55528357437477)) (node (lf 103916332548268) (lf 131952938975276) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101305049) (lf 1035945568885194836) (lf 15101305049) (lf 15101305049)) (node (lf 3260675) (lf 8559982881516640485388) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 96766418878476) (lf 1204357)) (node (lf 15503581351) (lf 1106004) (lf 1044956070835716132) (lf 15503581351)) (node (lf 13624729795) (lf 8855274920576303972398) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 1144050653250650196) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3457359) (lf 7674692289463813898254) (lf 11476885643)) (node (lf 103915460010125) (lf 126452897726548) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 918833285667848244) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 1022431474152505358) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013756563) (lf 3449251) (lf 107762072190996) (lf 12013756563)) (node (lf 11289668610479358230546) (lf 1144052852743716988) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 101553901350691461164236816) (lf 13691027532) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974931) (lf 15235022880) (lf 974931) (lf 974931))) (node (node (lf 4093812749) (lf 837765197128482862) (lf 7969849208440028119066) (lf 4093812749)) (node (lf 12416622761) (lf 131948912214046) (lf 12416622761) (lf 12416622761)) (node (lf 66526963769369) (lf 1144026463994544204) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905641238745) (lf 16845946950) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 172037) (lf 3195173) (lf 1044956069225103372) (lf 172037)) (node (lf 15637749927) (lf 16107044869) (lf 990896383437815856) (lf 15637749927)) (node (lf 112163609419908) (lf 918829987132964910) (lf 112163609419908) (lf 112163609419908)) (node (lf 62129454243941) (lf 1144037459110920282) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 43432789811215) (lf 3490135) (lf 5903633724897170210836) (lf 43432789811215)) (node (lf 61027123601455) (lf 1117010363385823237) (lf 61027123601455) (lf 61027123601455)) (node (lf 121509793849485) (lf 112162668904506) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 1022431474555158548) (lf 1957999) (lf 1957999))) (node (node (lf 10256777027746147745798) (lf 3473791) (lf 990876590483390486) (lf 10256777027746147745798)) (node (lf 33538661720085) (lf 12080021534) (lf 33538661720085) (lf 33538661720085)) (node (lf 8855378520966094717072) (lf 737364) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056403) (lf 1022413883576811558) (lf 2056403) (lf 2056403))) (node (node (lf 10551816850933027094542) (lf 1116988374025961518) (lf 7969741125347505913888) (lf 10551816850933027094542)) (node (lf 105016045559987) (lf 1080987063388209182) (lf 105016045559987) (lf 105016045559987)) (node (lf 1558312547387064394) (lf 9371981929517390020684) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2089211) (lf 5903597691702104670220) (lf 2089211) (lf 2089211)))) (node (node (node (lf 204807) (lf 3211569) (lf 7305586271203111387150) (lf 204807)) (node (lf 12550791339) (lf 963882479369502796) (lf 107764756545596) (lf 12550791339)) (node (lf 1646665) (lf 963865983809404974) (lf 1646665) (lf 1646665)) (node (lf 1117024664621465800) (lf 9372081019704308629600) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 3288473615) (lf 3514795) (lf 6789122476433113088020) (lf 3288473615)) (node (lf 131403384938639) (lf 139646433181703) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523106831) (lf 8855364999165921312826) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 1044959918186889238) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805780631) (lf 9060384798) (lf 990895282181341206) (lf 10805780631)) (node (lf 134702322458773) (lf 13690830878) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308434414017740820) (lf 819290) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852433461) (lf 124809335144496) (lf 7852433461) (lf 7852433461))) (node (node (lf 1335331) (lf 98965107015732) (lf 7969849211738563002400) (lf 1335331)) (node (lf 68723570860085) (lf 98967589650476) (lf 68723570860085) (lf 68723570860085)) (node (lf 139653010866382) (lf 1117005965339344974) (lf 139653010866382) (lf 139653010866382)) (node (lf 2089087) (lf 8559955859918876213260) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384593) (lf 3350935) (lf 7969714093854136991758) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 113258623877198) (lf 14765555780) (lf 90673421238059478307651620)) (node (lf 14564270277) (lf 9372062977818008420398) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 1130511268005314572) (lf 1958125) (lf 1958125))) (node (node (lf 14027071633) (lf 3457387) (lf 91269397528596) (lf 14027071633)) (node (lf 97318524526737) (lf 136347495727111) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040714439) (lf 1008908577555562554) (lf 16040714439) (lf 16040714439)) (node (lf 132507191877809) (lf 138003474497562) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50031738740763) (lf 11543814188) (lf 7674566195271317061658) (lf 50031738740763)) (node (lf 12819259543) (lf 1008918473160097822) (lf 12819259543) (lf 12819259543)) (node (lf 14430134423) (lf 17046683748) (lf 14430134423) (lf 14430134423)) (node (lf 17114783959) (lf 138003474776124) (lf 17114783959) (lf 17114783959))) (node (node (lf 88255274378863047984037892) (lf 1008908580038639674) (lf 14765260832) (lf 88255274378863047984037892)) (node (lf 1135011022429913260) (lf 918828887621337132) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101272225) (lf 1144031961552699476) (lf 15101272225) (lf 15101272225)) (node (lf 3449251) (lf 6936696424625011425292) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 103363488743436) (lf 1204359)) (node (lf 3288670247) (lf 737287) (lf 8560081975002093977638) (lf 3288670247)) (node (lf 1613893) (lf 113261375242286) (lf 1613893) (lf 1613893)) (node (lf 108203214755541699262988326) (lf 1080981565830021206) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 3020038157) (lf 3244369) (lf 990896381156114446) (lf 3020038157)) (node (lf 6936768500368374268044) (lf 138546787287045) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 1080962874132299828) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 693635713119502356) (lf 8389501029) (lf 8389501029))) (node (node (lf 3556941843) (lf 3219847) (lf 8560226080294565445652) (lf 3556941843)) (node (lf 12148170899) (lf 94563637493790) (lf 12148170899) (lf 12148170899)) (node (lf 114912858316945) (lf 138552156323916) (lf 114912858316945) (lf 114912858316945)) (node (lf 679987) (lf 1022418281489170468) (lf 679987) (lf 679987))) (node (node (lf 1279055281267048460) (lf 918829990421299246) (lf 990899680496353306) (lf 1279055281267048460)) (node (lf 16711622809) (lf 117653784674334) (lf 16711622809) (lf 16711622809)) (node (lf 103972048137830297449857048) (lf 1035940071327088716) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1121531563521933528) (lf 15235416144) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1220741) (lf 3211559) (lf 5682263785514463297550) (lf 1220741)) (node (lf 12416589993) (lf 16644087928) (lf 990906279042613296) (lf 12416589993)) (node (lf 98531217785703672605851654) (lf 927837186387722286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 138546787418202) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81605370651179753903570950) (lf 3277145) (lf 82473304375316) (lf 81605370651179753903570950)) (node (lf 91277957943849737030778894) (lf 1144031961552699399) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510062301325) (lf 12482986042) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584210991) (lf 15234924564) (lf 7584210991) (lf 7584210991))) (node (node (lf 1253401) (lf 1089543) (lf 6936696430122569564182) (lf 1253401)) (node (lf 93091568025198314593222676) (lf 1116991671687872542) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 16107044948) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 1022425978204897318) (lf 1728691) (lf 1728691))) (node (node (lf 2214846481) (lf 837768495663366196) (lf 7674638256163890004000) (lf 2214846481)) (node (lf 103916399648923) (lf 131948912345118) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388194831515674) (lf 1117005965339295822) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14020088513050675347516) (lf 990869992742436876) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 598033) (lf 3375413) (lf 6936669404126758780942) (lf 598033)) (node (lf 6862972516324592599178) (lf 112159112331340) (lf 990910677894496316) (lf 6862972516324592599178)) (node (lf 7047028807) (lf 9371909855430677545006) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579047833768) (lf 9372081028500401651824) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5435957261) (lf 3457381) (lf 7674566191972782178324) (lf 5435957261)) (node (lf 8781505959233624260750) (lf 1035951068658057312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920480632667160590) (lf 963872580610719802) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040714415) (lf 1022407285701640218) (lf 16040714415) (lf 16040714415))) (node (node (lf 12416393365) (lf 123151745007623) (lf 990899680227917846) (lf 12416393365)) (node (lf 9002839869819446395028) (lf 737310) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 16912449626) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 1022420481854636088) (lf 2023543) (lf 2023543))) (node (node (lf 3422871587) (lf 1135006071070359604) (lf 990899680899006496) (lf 3422871587)) (node (lf 4094074925) (lf 9371783753541599313964) (lf 4094074925) (lf 4094074925)) (node (lf 139653010866382) (lf 8855446074954330406990) (lf 139653010866382) (lf 139653010866382)) (node (lf 1720444884832075838) (lf 82472767504396) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1646761) (lf 3342661) (lf 7305649321597894688782) (lf 1646761)) (node (lf 97318390292645) (lf 1135020364721520718) (lf 118760544075846) (lf 97318390292645)) (node (lf 15638143177) (lf 112162266251316) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 124809334849548) (lf 1941675) (lf 1941675))) (node (node (lf 1543675923) (lf 3375473) (lf 990893083023835156) (lf 1543675923)) (node (lf 132503030833321) (lf 1080990363332509798) (lf 132503030833321) (lf 132503030833321)) (node (lf 1712209) (lf 1135009369000984634) (lf 1712209) (lf 1712209)) (node (lf 132506789224625) (lf 1022408385615937568) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12483518602) (lf 94566926155820) (lf 87971265249306) (lf 12483518602)) (node (lf 16577257623) (lf 1135019264605519902) (lf 16577257623) (lf 16577257623)) (node (lf 16577650839) (lf 139653412798566) (lf 16577650839) (lf 16577650839)) (node (lf 2023639) (lf 16845865020) (lf 2023639) (lf 2023639))) (node (node (lf 774711505958748292) (lf 1135009369605242938) (lf 990888686051000356) (lf 774711505958748292)) (node (lf 69823216705583) (lf 1135001672419541036) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890896033) (lf 139646433181780) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211529) (lf 990879888347234316) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p37650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc41b8d7507a223b29e7c0610a2e4ba69748800a79b145c9e0c8bd25d3243c44f48ed8c9e194c12187ab146235bc476893112421f043e1875127824ba49e5c301010123b63db8d77125e4e8a41bcfa10d1a010c01e84cd1f1a3a142528a5e8c9b1cb434187250dc61e0438187010f3e08fc07c847b02ce3ecc9e4826105220a2c7428f35006a08a49e5864d11da247c41b81f703b23d2c5169306a797117c2328f971f1a014c0218080a7931ee41fa4839921e20e257dcafb15fa02029e3c0ed010123260b3808082ff1da42a285b91192235c4398939076219b43f0417d82fe00940be53c58a3a175a9e1c29107e94f066ba86a717d94efe17c86d305b94ef694e874f0cce1ef22dfc3b1276e16fa9ddc38b070604440ac813ca7730ca41939360a6e71edc36e9372a76f21d443c88caa76b1edc3ba86d50fd117ae2f592cba59623029c7d38f0fd122ce48b88b28a7314e447a489991ae226296ec7b302e24b729d9c87910e923a648388e8a763112c31753af925e21ac3edc7af0fb61c641d653ad91a217a29d5d2cd12414ea637782e105b14e9e3d981770b754e9603f830ca673181c99c53a38ece1b043ec53a181d603229cfc43b0c354dd62d79374a73b028c21584aca73715f41c553998a3a13f29b6c493099123d646188f526d94e5e401806090cb243c4324869919a21a29cac5450ac54e4e314865ca7231ab438053898d764e229c7c733078d4e3635d87d8a66723dc33a49238da60b623fac7f512451fee3d8892f12661fec3fa892111864ccc33387c2a6831ec424386a526814e2e12b8692a7131ec42d7937511821f643fd870d12421ef29c3c93111814dd63d885bb0b7219ac9a947df8f5e1f7a991c44b03a1235636387de8b5f1eb449789330ff61fd449088c30b5d1fe63fc88d4a54b1ee4952439580c24c8c1ca45af8b7616e433387110f7916ae35393750fb10c262d5807d0b5d0c16184807706094e1635783f8a7071b44349538189361264018537fa67a4df63d787670d821f6a310c6070c414dee30486d708961dec319537989264d0a9bbc74f19411f1e3a787c6a6eb4cf43e1537388121fa29b8c40b0fd14dbe304860d04314db62db871b0ce923ce3fd88f30ce94dae3e28675124224c4479484d9122235c42653698ff223229b3c7af26ca1ef495ec9210ff6230449792bca6cb122c36387af0e1a1c443ec935d0b6d4d8e49288c2a6c3125c24a8030a6bf1f649aec53911854d6e016817a8837026420d811900614d661f586b305414d5e161830aa6ab18dc30e53538e2e1f629a8c60b0c1a00c29a7c7690fb1223e483888ea69b170435887d2a6971a742828483014612aa9a4c6ef268f248c4928900a68b4a5447f53438d6a4c2a9a0c9330fea230c49787fb12421ef438885b6a67f1ebc3ed533da65a24ba99dc91711cd4ce621d8620916b23a448388b4a66f03c418553298fc24ca415d53358cea231c48388f6a58f4b1c3f053338f6216dc38887c08fb31ebc3ec53318b6e12ac445c8c11262222a997c8c1265b24c44904853920e214a995c7af04960ffc15f87e12653214c4838936a64f033c066802500ea04f2992c39300c24c8e433880391fa200a990c3250e8204541c2531f8822113a163c0510c4a0b1c10c4363808208c40f0820086b30d643958362a63b03d40ea40ad807a0a44056410d821e04343a0531b86360f1a98cc6d3016602b4356808f04b21a4a98bc31907094c5601f875b025d07463be81d0a3d717e438351e58ad215bc3a051e3a3c6479422d91eaa3c7117423391e2a62700fc0af80808c5718243158692a62307840ff530f846608c4150530d83ce097a985c7b904a21a4a984c6d709261a4a983c051046a0202093c10b024d4c16115838ea607042c0af8126a60315ec2ba8740a5ff058c0e552fd88de139c29d52fb80a611cc04052f9a3f21bac8f752f785220c3297ac6090f6e1dd43a052f3852e4bb2978d2ed015e1ad415052ef81de072a976c03d01594bae48f8836a5d30e8c64552e782c6074a440c91d110121b6436892510554b963d692e10b760ebc460871325c71fec49087c4a5c31eb443588730ff61fe449088c90b7216ec38886670f894b7e1fe80bb03694b761d9871f0b794b6e07880ae8fef07cc1ef87f6a5b311f404052d79216245c43752d5821204b2446d2ad0fc11fde21587530146181430a88dd0fee2124446827b0ce612b2969c0750b594b4644886750ff223e2967c5410b0e1582966c93110d54ace95985e6a59724c446745398fea24ca299c53300f214e2964c503090612aa13dc6a904f54b1e95683b0a58b0c6c1b052c38b0e179a960c81d121e203a95fc77f0e814af63d786c709161f6438b85b6a5771ebc200816d07b209241d852b988ee1e7a95bc17707694ad61908740a5674a5446752b18ea21a9c1f087bea55f1ee419083c6a5531ebc0b692a90ff624843e0870d0e261f741d792ad92664aae492886ca5531ebc435892f075e1c643ee427b814609ea953c31107594a961908257078d4a8e23c865ea5431ebc46088c30ff61fd449089330f7a198c3ec489b901a247444d529f8cea24cc49288f4a53b1ec494dc5430b6d4a66208846d08654a5e3d8817707614a56498892e83a3182436c82170c65073e0e7807503a1196603a807b0619195e32b807f0cb1) (ReplayFast.packedGroup 6 0x10444648bd8d9e1fa2449c03f007a010c7eb860f1f9d223606a80d31fe520de36686308f57230449888cf0bcd1ce63b885a10f3d19364738917112916ae190838283af075c01e8041111a193c31a864d0f6e1eac34786830f7220dc27f86ff054616ac28e8739112625d44c948938d3e25d44be936713091ce63028ad1162e27fc581899114fe09243b386c10d46122c47a89251126239449984dd0c3a1f8405a82b9040e0b6c4dd45ab8c9e18143db87ab0f7216ac350873915a22c5c4ff8b031322121c12486c10cea23dc48388c7090e4a6c55047398d4218d430287b70f561ee43a68739117925d601e804112e9237e48388de92eb3d7479a826b1d0916ae5358a6113de29a44bd87670d820f6c2d5483783ae00f4021868d099a20da45ec9f312fe29545528a9315120f6c12486c1090e4daa39cc74d0d3e00fc01e8041008618143d587390e4a10ac3088e771d623c9c46e8917124e1f141e88273066e0d844ba4837807a010c5038fa11f1a129474248318f6e1ee4164840c901b1b0430d4801921e2004030472d8a2a167e97480608a732cac1ff8b4283af3ecc392872d27ce223432a8683134e1c1c326853914ea3dbc32786350f561ce43718fa11e32167c3ce880d010216940ad81611d822af47cb845b25b600dc76d80471ed6053c7d080e30d061c1c45e826105f220c40eb93db1e6a089c19a8061106e07d29edc7390e5a0d8c1c352db8e9a1a7c302835f06ba07ac1e886130f7e3e1646e8917124d22f63dc88bc957b1ce43dc872508a200bc41882f903fe0d7c45ec3f1157a3dfa418c7390e5a08641c3480d9ed6053c7d080e301e203ac17e8e851d3a021402288bd017e203448e883127be072245ec7b70f7206ac2068f848b3f3e84392872d1ede3c6407187810f463ea423381510bca145444f890f117a167c2ce855b25b6114401684111f1a1544760815f02514b6e2ad87b70d1a1a0c7cb855f1db6056404080eb09fa17827d9c7250e5a4f9c44686550d06269c3838a751ede193c371878109aa3e8478c80e327da1e8c7d481510bca4b6c22993db01d63eca96dcfa11f52119c26a87370e5a156c2ce88bd121e227c28b92db27b6160c075931f82b2020296dc49f089e4c7c0148f8d094a4b6c74253eda7da169404080eb0ada4f6a9f6c4d50f6e114c9ed80eb010216a42eb53eb858608629ebc1c927ae16727b7cf6f160a1e8a9f4c8b91033247440c52fb8b52020279dc8e9118d2c160b18f3a94eb1a0c346804d00a613f497d879d160a29d49edcfa11f2e135c74e4a758e6e013c029872d0b0629d47d4855f1f2d2c160278eda934f22349f38b05134d2af655e8bdd07ae2f5a55ec3db07c231ea4d3c72d0e4a2af43d186ff0caa269c7d9c39f01013d2e7d9881c934f3ea47ae87370e5a1a3c341804f009a01440298edb1d3a3d2c16d8f970b060acc2af89a6a7b322ec40ac91f10292c162988b04a78b118c2cf4abd8dfe1e043ce8abd01a203dc29885250a5a4f6421b93c50ada3e5a9e2c04b1ed63d747c68f19045600ec22c8b1b829e4c9255ec79d0caa2c6c97d8abc96374f6c28e8b1b25f70144027872d0e720e1a791c0ff02692c6e3db80810b4a175a29cc88d0caa4f9c3db87390e5a1a0c3928f230e0e14e43d18979157a2c1404085a5278a4f6a582c52d27b52166179839310ca216255ec5a9140314c404045398d063c8c383888d0caa4f9c347853907f628041cf808101da0b743db87b91996362c1ff8c3094030fec39c872d13c3013c028838a8a73223432786550c9a4f9c29c839f13c114e650086831e461c1c446864f0c9a1edc3d587b90a4a362c6af8ccb17e635f469886c10ece0924351848b0a721f82500c88d0f3a1a0c79187070c9e195432693e70d1e0e7c4f080f3054a4fa415149e18f3a18143db87ab0e6e1cb43dc808125f6013c5698b1b14022c142c186c10ece2af42a2839b0fc2278449a83110eaa242e48b890b0e414fa63db87370e5a0d1c100802f0042020429885251f0a113c1b685830bad4f8648788bca7bb247440653d7917a3ece48788329e47223432693e70e5a1c947d987a3073e195439687250f460e6c7918a4701013c8e3dc8301040a332c3dc83f117e6324c1e981f31e453ece9f093d6916b1dac2b088b50c353dee44e8809923e20227b7c1651e7703d40404979809e01441c3488d8c9a4f9c39a872d0d061c9438187010f424f7411f80f9111a3cec040930700a618c44bc8b04911b223479dc04100863ecc79a860f1f19223607c87250e5a1e849ee888c92f33ecc7a586191f2d223634187350e5a4c1c318823f0102014c3dc89ed146a223417c897907b63cec1cd83f0911b1edc52787670d821ee44f687ab133a0ffc125839b13860f5c188888d07593cee7bd8f3b0c323dba9f3c72d0d061c94329870127cb11ec3cf53e381ee0202326c64d1efe4f8c3dc8cc2a7c70f746ba53dd8e5a1c943cf81670f411936392872d0c9a1e8432987a327ba4f8c2d093d6a7c716b49f0c5ef1f5d4f7e2f193d6a7bb1c94396864d0f4616a49eb53db8b863eba9ecc7b70bad4f5e2e38faea7ab107c2a953d3914a1552476c06103ee20de97587fe8c9b19343ce8653106e1a0c3838fa91a763ebc3dc88ed1d8215447c68043097210da9e8c59f1007018440188be91db0d241f948378c9a)) (q (ReplayFast.packedGroup 6 0x4c42981c03f2605049e01f8126a7df022c979421980a20862228c05308a111560298454889f014c227444d80a61132229c05308a51fa63db87e883ff01040ff43cf8f720f3a3e8c7b50fa102c601e80b0815f00f405741e98c1a07a220ec60b083904b601f812c825300fc09440cb809a032a067c04d019d18ce3048632a5ab00fc96a413d809e04f2066c04d0199031e02680c68193013406440b3807a02ca095c03f02554fb601f812e8c631824318462f8c1218ba0fec04103f9081602082048403010410042038082080a218c043086110d602184348867010c2194437808610da1e3c7b9078d0f263dc83c887971ee41e543cd8f720f32958c7ad25611f563da87d48fa71ed43e947cf8f6a1f3a3e6c7b50f99139602684e4a3ab1eb48ea4b178d5e2c5a9b7c05126dd4a660219298a7cf0f6c9efc17725c24a5a805c26d04d2402a3f5c7eb00254f6e0638093012b0254349522ba4561bac91353b1a492490c3c29230a75f360c61882e717e54dfe228860b08321d027edcfdb216e062c89752e98e82046c974536b8d16097412d8741265b15242a58030a5f7474c92e85e524c14ba6345868901364d42971c02d004a127296bc4e30be214d2953c6c10c39139607684e524f1105e20b844ea5371c9c397879ea4f30254064520f84ae101416e51db809a014416d4e778c12085c73b42778d4607cc13b51d58f621ebc72651b38ee21b44304864f27611f8636287670fc1450e306868b04020a8a889c3011f7141f61cf907c98df462c0c390168f531b243608c6e8f4f1e9c39187a8a21b43b43015023a046442c0c891d8a21305940ea50ed8b4e4bea86ec18503223fb2863c15b02b21e8a840c5a50b0541fe4f0802b022208641c5507d873a0202839c7730caa0e743d0506ba0ba3edc0c59040a05341cc8a181ad22e540968bd9149035a41e2810c01d003e05ea804d113233e062c8144ff796d607046b54fe38da214743834fb98da214943834f6b8da2194c29087009e4f21d443c8f269e0f1eb47834f19a52a2362760c69f0e9a3a1612583ff1d093ac60f9920e9d0b1b243d68fe2911b1d3434f87bf8f5a1efa435c6091ced018e0318f6a8f8b1db445e406380c62c5c5218041065628b44bb83e103e61f14758484b8eda4dca424c90710951f16031825706562c5c0eb8e84867300f4021852909a5018e7b580630672290c0eb87510e5e1eb4516899913d61a7c1eb87c5124224c44358edb07f60ffc76044a389164a72031cf6b00c601c419c936f0e5e01b40eb88491e321cbc4468a4b13323fdc2514849948628b43a683390c1228cc39781d71f7221227cbc18b1db90ce619c8f6b937627023e0c7ad0f813b6e12592a69cef193c3b7883686733b6c19c497585021a4a19cc339145924be87388c1a006062c8bf43398ee6290c195806d00e2075c19c8303112621241f8804112ee0f840f9920c909301b403883030d3e18143a8832b06422234525897707c207cc4cc8a330d92091c3b388c107f639dc34387030c6a184c46c88dd1262245c47188490c3a0ac413b48c18d3e1eb446048f78da2148c38348c194661d9c4cc86c900e2018c00c82190c0a01b400a80c71292230431a8613125e2362460ca3300c6006c02080730e061b44506844f017625d2449c64f0d9a1c0a446c40711790ce652181d71126230419c888d13320ffc4f5488d8d3e1d443d68f968673075c3b98ec103ae290c44988c10d3e18143a887ad00da00cc00a80630f020fec49f899913d60f5c1258311018e0eb4446886b1262236442f86150c260ce419e8465029608bc99248c18ee600f40208251054e230476089991fee23da760c8bd149523de01f803d00823b02460c3bb007e00f402090f32016062c8c1489394861a7c3b987510f5a075c44988bd1496266446089eb07ae092c18883ff1ed5230634f87730f5a00f40318019008201c41908251079e0f1c151816b07a223dc32786f504324c2c1c184810f8a1e644908741126214fc46085bd143923de4cc88f71fef100c4a44ff38a8a16e27f1c7bf265a4eba44bc907112d23de01f803d11ee183c88690250322476a47bc03f007a010c88491d503224082449c8930c9e28cc1fd8a430d3e1d443d6899911ee3ee64cc86c507f61a7c3d6803d0082094420382a714960f443b387c5124224be498892f0fc13ece7d08ff7031645ba7d0c18503223f8a7c6c56d0b5923de7c689ea91270fec521869f0ea21eb447b88931f2d3ab63d6937f0f7d224e01e804104a20a9c1dd8ead007e224c872818721a123de1fd8a430d3e1d443d688f71f2f27ac4cc8f8d87ae092c1888f6b875a3c1e971886a91ef183c01e804104a20a9c1dd88f71d5b048c50948f7807e010c44990dd030e431a251c03f007a3ab473a81911e0d128635087550c0a1ecc1258311075a21ac4388931120e236447b86110cea128c2508e7a9e6b17f498e4f2792764df278cc32125fe0e0a76dc06f00da072a760d0ed236606448044eb187e24832742c321080a39de1fc83c6962f00f402082f9049a0a8a55ec27714eb237448b884893771d6c4dd4a698d0e1c1a4ffc85310e127be96b8720937700fc020831907360d7a4d3c1f31e4125f610e8f4692eb41f4840861920fd23d6021927891cf01b40388302911b223401e80411f72036c835488d807a) (q (ReplayFast.packedGroup 6 0x1372a5ec1c122fd52ee24985d8926319dc33f8930995f1c8c39587e90d0e0f1a603c6dd04ae24c25eccbd907c60f7c6034bd9995e0f945ec54b980f2074aa5bd32f0b7552d603a853ca96705b41d754b186360d72a57c3bb02f90a6614c8692a95b20543fe54ab8e9e504499792dca95309241d854a78dbe1a4aa52c5410aa5247e200891ea9470c6c3a0432f915223744858555065e1e2aa50c469045e527e2cf8512a93b4da449c87dca9371d843a29484a9331fd43de54978d3e52563a687bca927024c067549184a24c6aa47c08d25d907ee0fd82a0a8ff150ca3f548d82c60202a45c92b291320940ce5483a90617a2a43c16b079d521695085b70cce19ac3de933d0fb151fe3a78fa1254216dc499947ea907234446787f5252a1ef433187d8a9034a542db947f8cd61f62a3ec635087218baa3dd3690b7151e699e87bea8ef1b64317547582460f8c2ab87bf28e722ac495547181da0b72a37c41108994fee9fd892aa80f05b4a03544f8e8a1d94a208589253a10e4462944f0c5d51b63a385450b124ef2a35c5c1284551a636a877508e211fc31754678daa1dd4a32c6330c5e08dc330546383424572a30d3b71185517e8f791e909ae41eaa2ec92b0f79516e9b185b6a8b30f8c3df54578e9e504243bc42d10ee0182a2ac47108e61e7aa29c8af1221514623f927ea89f237431a8786a89b47cc8f4855f2295512e1c6835aa8934da439053bd88564ef2a23c091018d51163ac93eb08fe1e8aa21c7f512254eb645b879e91d7059c2da48b78486196a310c7470c721e222c5c5870acf3e849d641df8916151447288eb26c6226445b85bd09be06b42b340b788761b0c24585450f621dac303874f253a231c462889711d222cc48584df09b22c143108561017602dc234822303be162c3ff8845041551062a28589253a50fe2b088b31189216e42d87fea87b057c095543b84ae0f1aa1cd42d0b7550de2008875118550d604880cea86747e48f9878523910bce3ff885b05e550c631c93718d424dc29ded3bd25b950be499936325b950b699787bea8571a9c3df5429885649daa0dc1c102de506a7d0d3630fea3e82a13c75b06b9509609b88190fe5508e35887cca84302449d0541f81220322a0ec5fd0f4d506e2dc9419a59617a2a0bc553282b22ac47054138b8a1f32a08c6a50f79503e99787c0a80f092ca03540d8e8a502e35293f928134cbc3de540787ba1efc9d583b0a80b03b40665403912e231aa00c6b10f9d4ffe2c785e6a7fb03dc0e653fb8ff2179a9fcc54527ef121c2db53f5a0f606a482d53f3847208129f5c7590f414f9e120865aa7b7122c2db53bd8aa64eee45488c4a73f1d242c78786a71f1ffc42d82f4a6e310ac30853338b1a1e1a998c24b07694cae120865ea65303ac0665327848e23c298cc41108a14bde9b485b6a5e316243c352dd890e4a7296dc7ad25b516fe3d985bea5af1ebc99452b78f624cc2954c24927cd4a9e02693daa0ff0c9483f48b58c0e22d2840c48725b93fce4f093ba82ff1ecc0bf4fa18f5a4ef2791c03d26313b6e01e92f0960b1dac9cf49318f6e4e3a492c6c92655247e1ee92a8923b1ecc95b491789624b5a48ac607254d1f863d787e0921f1edc9b8490d83263e82484c7b31db5241e0238f22901b181c406490580a24faa47ec23f160923ee3d78ff291f31dc484048e3809e4c9a097c03d025d236e07892f68c3f181c30f43b18f660ec2308c6050c21186e303861a83ef00e40fb41f5807207d2217c03b085d10b601d842c814b00d40524137808e04da09ac047026904ce0238132824b00dc09240bd808a02f2060c045018102fe02280be841b0124106420f8092083a105c049041507e601c81f8887f012c21f44418096110221ec04b0879110e02584428fbb1ebc3ee461d8c0e1872453c925114d235e49288da900f24c440348af9262238a442c931115d20a649888288fdf23f43f7484391fa210a408c8fd102121f647e888490f3243c43e4841921e210240ec90f1039213e43c884e905f21e4417482790f2209a45bc8d7116d22ae46b88aa9123235c448482d91ae20b2412c8d7104923c6483933291df241c48248dd922e2452430c91710c122a648b88a890ff245c46e487790ee21fa466c87711e1228e43b88a2911321dc4444317919a0c5a43dc8cd11dd216e466885a908b2334422483b919a20ea3f6c91f0fd9217648f887a8fd724743f5483d923a20f2390c90d0e41201e48487208ceb23ec33a480591f219d218bc85d062d018640380608fff201403047fd8ffe01823f9c7fd00c1004e3f980128fdf1fbc00947f18fe2004a3f6c7ed00254fc621586a10ea612b404e82a703d61852963c3ff0d921ebc0b8824b258d21d643a887912764cfa9aac6b90c0e4d52461c40102ee0ebc38f87af076219cc38c866d267e24cc49288c30b7923563d788d4875b1ecc1d643b58f660ed21d7c7b3075d0ece3d983b28f7b1eb43de47c38f5a1f0a2ddc7b10b7516de3d885b68b731ec42dc45bd8f6216f2309c6050c25185630286148fef1aa43fb441780a6105a93cc04d24f1444e35791128f8b1edc3e248bd8f6e22f29d0c04d274120de30488369fc71ab47f143398d5a0ce20ebc7b503ad4efe12693be858f08cc16340ad81e202b29acc25126b14d363da934ca6371ee498d53118462) (ReplayFast.packedGroup 6 0x576eadf853caa7b01eca9e55d98266003410555d7861608fc12087a6abab11cc22955d38cee1a1426748ed8d6a410a31ec0390c7a18dc47655d180fe01dc29d55cf8f3a197aae6c1090251572e0779108ab93558c09485b50eb604329a4c6992691571e07c853b00fe0c2aae2c77d0db2085c31855c38cfa1a4415055c18d661d743ea55bf896613043494389844e00e40238145272d0e061c487330701045e08b808b077e0602adec1170e8156ee18c874083cb079410055b98ab616b2adbc10b025156d61b983690e8156ce1bc8740ab63139c2be844cab5f022c05755ad812e05eaad5c411086556a61928030aaff55fc40755a78112039c06447dba52a4b343ed55a58e7a1cbc1c355a38f66568c4788871126e1f6aad1c7150e3a568699f92ad0759567e11c8200a6934d243de5555a7025552acec23b03fd566e3b98382ab33069c0a19583020a203c40e8134801f4e5c030881f111204dc007843cab2f119c2f280e30e59565646e878899431d4c3aa87471941564e3b2858d0ac1564614492ecab1f198c99f558d900e2442ac5cf850c21562638c83acab0f035c06a91beab0b057c1a483a4ab07021c05f558181c60364836557f903a04ca877c037007600e4877557d8efa18ca7cec4671f39228643d88a0aaf703ac1648831254d55e641d87feaaef161c2c68d40aaeb15142a08dfe996755d465987571c2d55d63a4874b194551d63a89474a63311b498c557391ba24d2ab8c2f9081955be0ec81f4aadb0a340ff556b9d7a0cdc798556987aa0f7c5ee4c018d3e1a9c600486d87fa092c96f886d0761559e128955f2a5955963dc8321257d558e0b093ecaac309441e554b982ca52e42d6555f8e560f32a9dc3212a75557619483ccaab7161c09185410aa9556607780b2aaaf03a406655558dae1a4aaa9c08b02f55546048817aaa9f039c059554d8d924cfa838c1ad20e1552e430833aaa931d741f4831b0f9e19fc1e6554782460ceaaa2c321070902de05b8d5aaa871d143e0554187ca50ae3a7942aaa230c8420395112a2954fe19084070791538e35094e2aa7b01d4185553b880a095c1e7553988321532a9bc487095954d609185568b374fa42cd4823a70e208aa99c7610fb9301e08c854d005205ea204c409180d54c63ac879eaa5f4dac1e3552d8d660fac3e754e98ee653a2a95c7690fb954a610b838a9ef73dec0525527822204f2a92d07f0432009c0bd55238e2e19ac2db552182fa45c2a13c39b284d547e49c892b0fbe1f74331951d8e1a1ef2a8cc1cf02fa45faa8bc6db2a2b1de420387e8aa231a1c1e7550f84964a5a05bc0b71b0a5444a8a88c511964da445488271272543c2f785c11a3605bc69f85432a323534a8b8d8128da35c2a8dc3e9191d545e2a187732a2d54662e78d2d0d8e1dfca8b8d810ec24cfc1fd8403185a54642008cc6aa330c84a1d83d107d20fac647950d17dd545e3ac87a30736323c3ab81230aae10ac6b8550faa2a4da449c80b71b0a176ca8785dcaa2b539c69f550fa746543aa89c6b30f9d53a63ad94e8aa2302dc6c28d831a7e150ca4d8d812a2217bc0b785b926d224aca8a875b2a2554563b987a30736544e64794590d3e35c2a88cd83016e36142ed85dd1a7e51fc7d087671266543e6bc844b03a253e461654fd91964da49d9893929f954360518123033d542e03a8128aa130f5446152d78d924b5aa83c1eb0c25541636b877b089618baa81c47f0cc154060f987550c2553fe20187dca9fb10043ef94fb8fba19b438c83b4a9f3100ca7a54f787ae2422a7ac6c90fbd509e18c9426a9e7235466b4e5b8e9e1f02657c75d0f9d24c60b785b885eb32bc49887ce84df0e341c240b79cb602dc6c18cc7121e30b469f824b07fa05dc51b8a3b0a8616e446593b329d64a5c389831104de0f446478d2d0eba17542e98d710f9e35346b386b10b0e4ef468d426f91964ecca75871d07fa092c94b882f118e225c42987b109160bd415e826f264d243e3bc86dd121d53c63ac87a2a9df1d8c48554ed86460862a75c3fd04962472a74c39b0f45537633487bea553093416e42f587fa0bd2821c24d0d25396e05b8779147628dc69f8cc70a8605dc2dc88c71196214c44b882f1cb61fa436d86dd1a5a30b41fe92a905e9396e0bb8d3f0a8616e446593b307f6102c616824b07ba4a5a17ac24b02ee122c36580bb09ba4b7c26f82bd03720afc071845b043e0bd40a1885a84e305dc1d940b7816e101c19087790f6e1ec49b993b50fd21a1c35b86810db60f1c1e783d102d650d4a6e88c71196225c4138e5b0f920fa41f58d3f185a35e46968741191e2fbc1828607091602ec08c8123264e04b40cf82712085396e6388e5b1bca171c24580bb0ba2137c21d8e2a816f101c1908779276a1fa434386db079e53a42e88a3b146e35e46968d4d016e34faa74d373286a30b46968d67039e02ec0e0907aa9cf05bca72c5430b71538e2158614a9c30c6c9b5931aa9bf122c36584dea9bb16e42dd8543091636f2a6dc3bf0e8153669c08692a9af1ef499e87dca9ab4dac1e654d3811200c2a68c6a70f79533e12582bca99b1dbc319417f82e205faa2cc75128b1532e3648c46a99316bc3ee53278d964c9aa63c3e30ea21f0215ec0bb0d960af2a62c8071241530e400880ea98301fca5fc07b0b69137624580bb0d96)))) (q (q (ReplayFast.packedGroup 6 0x578411e82a2938759e41f687272cf61cbc359859b2d1e4f940e3863d0f46558c4e18ebea60b4eec2aa49c3acf61acc1f6859b2d1e4f940918f1703822cda31ec63d003e019c4e1812b1d7e048c50b463d84861e7404093130c7a3afa915cf090aa23c3a31ec63d1e2d28be27795a68c7b06440c296831d063bec25f808b2bd1071e35983ed2cf659e4b4793e50b361cbc340868b0c121c9c13087a10f3e5a4c03f806900e2086c11a823f047659fcb4693052bc23c5c7998f8b1f62183c5178d711ade07140e3863d03b248ac79b4eaf824610ac757569793d6005c00a8181143a05c476e8ea10322399ab4ac5450b715a4eb3d968f0e5e1c9c1f6879f2ac61cbc393860d04021e7cb4984771e663e2c7d8860f191634ec0918ebead271cbc39387a12d1a3ccc7c58fb10c1e28c4516907cad1f0fb4359806d0c5a5a3c78b569186021c1ab47c59b2cf21acc1f6806d0c5a5a2cb4195631d7e064474180ab0b895a363058432ad1701b403b80f301f2450ab44d08308fe5a0a43dc87b0ffd5a1e304860b0ada11429f2d67527c95a1636284a0ad073e9c7cf85e51e2d5a0625c8475086159eeb3d859aacff0bfc1218702acfb05b40e08edcacf7073c78b81c116d159e639386b30f9925e6397873d12f1272e01f89caacef3cc475e83351ecd59d6036806f03a959ce0af93ecace30cd4797566f88ea03cc25d853cacdb24cc95583aeacd7182403580690cb53c9e1ff8f27121159a673f81911d75599e40187a4ab67182cad8c47708652a7654e816300da0752a2ac0f32bc120ce400883290b7216c178530582ce020411f9304a7cb1cbc3938a9d272744243d1530584760a8a852c0f30a6942263298700a1071cbc393847d27c93c0e397872728a93a7611d82009627048c69c4af79e063bf419a8ea2953b18b497349d585f21c0a2cdc3eb1982166c0b8816d1755272e085886581164d42401c60900fa01ec32d462d80ee03d407791428b370fac0be8efa8b03232c9d983ae8af3122c2dd457381f214ea1c9c6bb0ec24cfa1bfc47306fd0de61d287810b3604da02bc04700ae416a1abc8030b3101663ff88692609015e0249089009642a402b8371212a01643ad8393215e0de4239846d21660d5c85243798eb60124844804b215256ac852837f21660d5e3c28379153a420c2a8835720910e4e0ad857308e216c202cc04921120dc484a8057009642a496a9049072642bc0ad857308e216c494c8797214a0d8c02c90b287274b54824804921120dc484a804b215215e42a890a508da0e4a2bcc0492112272c19a836321050e4e02595ab21510dfe11b939286f31e143078af680b3420c19a860f13a9015e0249089009642a474e805702b615cc23885b1009e0dfc1bc83710f4218a49bf4057809242241bd805706e2425202bc38d00ae41ec0249089009642a474e8e9b02ae0dfc1bc9321027a15e42c0874080af0124844804b21523a7474d80570af21604ad94057a15e56c40249089009642a402a805700b2599c314862d21660dec1b8821721424ed484a8785072626e45898865080620ce41981c8accf0124844804b21523a7474d966706f60dfc1b893210279599e03e845108320dfcad9462d8c5218b43cf55b18092422402590a91d3a3a6c2f290ab08de139cad8857d08a6106431695b2accb03c497655938a8a564ab31c3210efa0e12b30c32704b60f1ab2fc6b5054d59760b08126ac231d1cb08565b81e203e426646f78dfa1bdc349565981ea4422b18c86b112659541199630acaf1d64a9656558d9a193c38056538b1e159ab28c6ab2c9f0fa4657564d8ee60e12a42c7690a8a5212a3cd4790fb11c2e2a293fe8e131c2c33b8708ac971ab42948700960b181c58256498d9e5452b23c15702794ffe3de932f27b54b2e96593feac8b1d942c696438f7a510c3c355e78452579ab20c8af124158fe49488ef0dd958f63b99638ac7718fc3c353098c124c22b1cc7b9256958de10c8382ac1f583c309563584720c0a42bc80910ad58ceb078786a8a71e1ca29861aac6303e4181562f894e13fc380562d91be231ab15c891095958a630884a71123224447052b9886e11e495c5627847a0812b12c479086d588ea1e87a2ac434f6c9b4892b0f85587e1c685850f4558763db87792b75586e35d869b0a1a1bb2b0cc2490759585e31a82e10ddd4d1635d87610c7e4d1499f536d8a364db2a4ac699292a30a2a25c937126a237c46e86130f1207aca25560bac1624dab0ac31b258a0d6c0af81289203235c4805595ab2a24d2b09c63f0c26583c3c456118c7e1842b07c8d71225541e46f9506ac1b05949fe560b91de1bbab04c77307364c5ab03c75107ae1efab02c1610b5953863dc94e0a68b4d1437656038e9e1ef2089c11302b604f42b583772c01018e32a80630101044e08981152c031e5c3c88740abff04540898740abfb022407392ed015e569c06388ed89261b7c47648139112204aafdc0ff024957e633b86850999533632d94cd0cc1134e269867d099557de26384b70d2557d6193825b079957ce0ae8128abe320f410582ab018d57be33f8691099d57b637c86f30d2557ae2fd87069043222441055e980ea02baaf3c0490072076431e820d107a20d43f9864103ed579607c853cabc701d42d955e1897e14f2aefc0f30a75577603f807b0b59) (q (ReplayFast.packedGroup 6 0x57fc09e572988e21132b93c08901ce02bab92c10902790dbe1b783650e815c8e96096feae43090c1d2571f82165bbab8ec75b06364792b8dc015003a0202b87d70f02515c660868128ae2f01d403c85b4ae2b57fcb7a5713882610c2b88c12b2e1f4c54086434f898610c21a1c12b06860d3c3a0543d869250f2b86c34926050236046808f0d255c2e2b895c0ae1311ec0ad97078ae216b2b82c47908655c0e26b80beae0306b415980bcadff06b4ac156fd881e186421f56fb85260c12b7cc085094a0292b48c6af2d2157060ad95269ef7039c9764883807a03bc040451388c2036425280851ef6144a216c459081e10f4216885d11050b361f695c085830b04166869284fb09ac052427584ea19a413e56f78be60732b7ac15b0ae204f2b79c04910d31ffc434838e908b211410756f180fa04aa08ac577022a04f2b77c16102514b4e03c92d2addb13e4a0f400390fa4e5c001843ca5b303e496c56eb810e02f27e1c34f2ce524364868fc303123f2ab74c75d04015b56b6a81950312399ab73c2a1054e03c405748e58abe3b5a46bc8d711c94c3e987890507095b960489350ab330354acc56e19de617947784f5f8d165b82755ceab1e3e3d7c19b8ea8adc7035474b56e1854e5b4415256df87362a72b6ecea3029a3c3a702c63b1c095b6e0a080ff02655afe3048d732d5235c26d9c6371b6525f6b5f897d1e615b6619b956eadaf05440a48eb8ad8b039cb6256d59dd6061c73956d3808200f415356c98d161cf43068727054a0a844e596c887234e5c3c28390ada31834acf56cf82c216d2b66c12906b95b2e07280d71d2d5b1eb63835cad930d7410056c7870a57360aa95cc9e4305740ea4eab9e423aac1988ea49e430ccc19a8f208723219c1c8411f8d661c9c08f87cead8b022406356c3897e02bab60c60b2d695afe11482231e3507e6abc81f8ad7b5af40c981891d415af675581851dd55aee0af95b6ad73036c0718e7aad6f009409456b5898610d2b59c0eb05920c2ab53d38f1ce60644755538f83264e3ab43c36b25515a1600e8065015d4f161a68a9ca71f06547314f379e6e3d6410f8f469e6f08b41118f369f1311c4b4347ef9d72179475b41c788e216d208fc11f038e1c9c35985ef0f99108678681851de1047eb5383ed2d0a071c2f183eb0e5e1c9c359946b2ce63e243c0879f1e2e3afc08f8fa683db0644735411fa71e07b454e96730c1610d487795af1f16154408f8d37197605c476f41ed8d02182403c968b2d2222da08fc14908c615449e295e11a1e285469d88bf03e207b408f8421272e1fbc0688083015d5ac6478887107653e26b538f1707da5a14b5781c72ce61c9ca358ebf03223e24ad78e82ad5f01dc03a83a4ad5b01f403f83a4ad571bac7ab483381c220cab54c63b1add4d1634b9344ad0b5a14b53c1c70e4e1acc2f987ccad4b055c0e5462d80da18b2b51c15d27d95a861d7819b2d3f2094439569d8c6e3602b4dce090c6e3832b4cc13527d21662b42d6851ed15a5e31b8d7aad0b0fb40e38f172d0a182c393946b1d7e10d40c88f8b1d06578414b83351e655a16b428f16ad27034c9cb568f821604b2b44c12700ce272ab42c3ed038e1c9ca3593ed025a01d4012810b015e3bec0c38e82abc3320c645842b18fd52fe23a968c9d5f1824121865d00fa0e9254ec60d1d391286966885e838f128454e81c70c12358c6b286391f61128654e81c70f020fac1f683d10e5e1a0434486090d6618d432b8eaf0cba11f423c870705220be426684a10fd20fec6b18c891aca330468a9685184d12863048d63191235946608d6d1a2a309c36083ff09413abe39386b30f9a1acc34583ed2cfe0904151807b00fe071c3c086090cae2a74340968d0e0e12fc6b18c891a724fb47578d1495ef3b9c76f83351d412a760e387810c12578457b847b153a52fc32e4f098c1e3c229f2c14302692a7657b8a9d038e0fb435995631e2e3ec434093e50e060a4475f938f83223a0a767c04b008e3b3a6f7c0e1271d2bdeaf081c70f020fb457b807d00fe11f41d296789bdb02bc012812a95ef071c57b858f1f4d2bde1f695e1038e37b457b8fb10d021acc6f74af787da01ec9f68a9d0d665784b45868b0e4e59fc12182410f9a3afc1518c83097e02bc57b808b1f13061477d4defa7ca0bfc3814ded8c1610cc3c086090c1a080432e8ded1f123cb47d2860f1a7537b630487810cba1634b3c83a502b259d47d886091bde18e46f64a9d8d660fb4af0968b038e1e043048a9d2d1159d6397873b0c12182c2c184e7089d57860e3878107da182435995e1153a59d43169689a212075403e807b0cba59e2b3dcfa30f0a3d92b3ccfb11f4e1e147b455e1838e1e0435996832bc21e04304865727ca3ec2af0c6810c121c0438382ff08fe19729f2d3e50c1235e431c8d70a7cb182431d863f1add18f60e08b668b3715c4ad241c787da1acc2cd967b2d1e4f940e3968907da1accb3d968f27ca0fac31e803d007e5a5a4e1c3b30ce616f231ec6b30b3659e4b4783ed2cf64f940e3863d0e4e1cbc3d195631d7e270c78b95e1190559fe30695e9847a0802af0c60903220614af095e90cb608f479983351ed157a6340860d0caa1c1c10082911e660cd473855e18c1a578432a86ff0402450c25f80af01163b9c19a8edeabc31a2c304865b27ce) (ReplayFast.packedGroup 6 0x67ac29c6970c7e1bb2480c9010dd961462de866f121543fe8c6968f21fd613e0b88bb2b09b062c2ab584b8ed6242ac24c207308f0e341c146318daa1dd431858458b121552c21c24511e161063d988c51196242c9d98671076960fe23b8430960b05dc2df41df8876077c582583d808200f414f583b8b265ff2c1ac029306960e628d98378926133ac1ac02d030560ceade8182b0631c74478582fad5e4bfac16c0a30d5209e2c15c07b00ea0c0ac14d105203a06448e75827857a60749b18850b04b1aa44785823847e0c0ac10c197239d104e209849cb03f094418d83e7079952461f39490b03b150c24585bcb0371a749935819a1f246240c59014898b12d42628692b02f150cc085815aa7a5fa2c09c8df111e4fc2b09c6972c25604624385bcb01f0234057580d84a2597ab73d6e701160a9ac05c0f10165602633b868509915f56bea83ccb00f1ac49b658058ea61a5c31f85430856121c308962d0b79600e31f9500b0031afc37751578ede18c284cd099239e069c8ab52a5880a4a929adc02926b55ffe016812caffb01844518510aff701e403e81caaff31d942c4878aafef058409557f580a6112401857f3846a0862946c58925194cd699a85bcafe303ccbaf57efab9a0d7abf6c15b02795fae32c97e981ea072abf3c241061954a63be9528afcb1b6410981e92c4e18c2bf1c0990116133abf0d5bd02f55f7e2a185bcafbb03e418657db824632c2becc2d927420b7abebc3272f5a0f3a840c7610ed237ca33ac4870cea23c49d988c72101516e9a7854528b624cabead7ad2d995f4e9b485baafa3022c05855078c7e1d1c34b960b07260b8449b950705415b3618d96cd02164b14ace835cad9b0c6cb0a81ff00f608ecb6657cf848611cc33057cd8d5e1c1a0fdc24f03f55f2e10b877d2b8a0e0c31a838d0f11585e36c82d92c2e18c2be4c25726355f1e12a821103d15f161708708af871a7c3a68612af8308540f454b7890e52dca4b57bf82de4dd2afad7ad2be95ef631f9595072538563a3874d1c295eee35588bd0e461f3ab58c7b32d615ee61218660ac171aec34b83930c7e582abdbd5150d0e0c7abdac76d0fd14ea636c95c5042e18d49d457b384a24ababd8c24d0d5e1a4abd7c1770fbe1f74336866b0e2e16fabb3c6c901765d9c99f565f86420f32acfc6b52cbe567c15257ad804e00ac0bd5439890e50e2b03c7af0d92092c1ff88f110e2231c1da94f78e3e16f264bcc9b090e325a427c3e1048e0b9c9588277109e24b2500c52f14014eaeb0393ab29ed586618883d529650f4e18883d32c31381631f8e04abb703ccaed40638ca6018aaaac6092aa953563dc94d4aa5f1ee4a97434382be0d0ab64c6792d91565e0a89596a8831d94a20536b8f724daa9bfc05326fd4ade24392b6a94b1d3ca52557f835a55fab8ec7b92e395d763b0975c855304141545701810e5c029dec7532779450e33c9142a7c7013c9f1570381b25c0a13ec0dd04f95bf623296fcadf30364b7c56d9843a5b62ae7c2432b9d56ae23c95aa8c431d8c31057ab88ee16c2bd4c4ef28095e3e239978e8c4711cc311575b892e5d6ab92c1552e495c262fa9708af4f11e4218434f88ee0d3aab7c21d2add18b633c862cad1719e4b4556118d2e58427afc6791ebd2c163618b04aacf0facab3556d847255b2ac3c0d92b0d56060729580922b1d9c48a49078282241a406c767101924161198904825f057409748db847e236a7bdc0891ef551be0ae95b680af011402b446d88da51ba0ebc67b03ad4c460209310863f101c957431d863e0c72bd2c1710b755e8e1f68caeaf43101c3e2579f8ef21fa2bced35d267d5e6e23f85b4a737074410b939a919308fc464579984821982001c15f00055e5e23380e50fe55d5e07980b2801f11bc273845280073f0cb8c40018096157c007800300025d5abcac07f00f20c2abc9c07f00f20c0c369830caf2301fc03c86df0da20c2a16bc25905ae0252bc7c629089d5e3607684ef283d5e2e36f84fcaf131abc382578781e25d7a44dc89b0a215e1607984bf2b5d5e0e0118432af03068cb75577f8cee1a1c150577da3ca0c2296cc24125b1025e04c80970d25188e31184e9089d0c7618e8030aef71b4424986ad0d254f8e0ab93e2aef31ddc45e54a38f72528abbbc2c12eeb03ac95357738906129a9a3d3470de15dc63ac946aaedf1ca439887a2aedb11bc22756ff82ba072aabfd6ff020a55faaf1c0792bc55d66bac84c8899756ac265576b9252237c30a5767aece06d2bb4c0e9283d5d9e4168938aecb1cac1c2576387aa0ebabb0c0ef2ebf022c976575d8e8a51e2badc0a904a6026abacc6b525da134a45ac43b0c6e22d29cbc43b0c7222d245fd397117e1672adec1192b7907de1438692802300440fb5757903e04dabaad5bf015d5d4e01d8461272d5c0e0439702855300d407181430342011c15447958f2a1e6c086575189f2569a221c44311120182ba7c5e3039d5d362f981cead8703ccb61574b89de03b406457498bfa0732ba3c5fd02ca16d2154d397103e04ca14fc29f0cfe0aa2ba2c1372e8720842205741805a5c127a5c02525d907267a581c8ae7f11cc228573d898602bab9dc1670f3a5ce623f85b0ae6f03bc057573581de4bb2b99c41108da10c2b98c45b08795cbe1218080ae5b021406980beae57))) (q (ReplayFast.packedGroup 6 0x1d246b186050f1a35b447d88c7118a232c45488b311ba242c9d985550aa64e5418a8313023a108c098987507a20fb40bf92c711862fac1d58c272db61a8ca94881b1aca1fb4360849111e161d63ae98a106b91e366aa826f0eba0c642a187490ef222f46b386970c7e539446388c511be22a446e86130aaa1e340f5811d071a0d7a26fcd5509be35b42a199128ccb61d499f44df84de35546b1817109be0fec2058c2716c219946b398051a2a1ac41d3817d2f46644226fcd551ac6150c26f8d6d3227637c5b044df9aaa05c4302877f0f6222f42ea8d671a4e1a5cc0e86bd0916231c478824b184e137c5b059119ace309c0b88beb060a0b9c8c5583187b2092434e9830b21f0fec1c9558d8e921504ac6590d865a1f62c85c6090cae3ec253ad311070d09de34b82e72a0229d413b573781165cdac5fc6d10a3a626494c84c8b1031b1c9e944a1862209240f983b309420cf2be2c0a308561a8c46f888f10924dc4257982d0c6a13fcbe250eb840607cc1ef90eab04f359c6b6964919815a7e0b692bb2d3e067a403c765100d449e0c29126ab430ffc364824b2b4159b604b8178a7a705b4200966d267d201e3a485410b12201c9e9432d8c7e1a5c3b08749126e24d4c1388df11ba184c1968788b0eb4d742dc58518d924d7a9ddc555277616dac13c63f0c0a1d843d78749126e24d446f88dd3102242aa77d31107014e6e96688d88e4305dc3d994eb30826144437466582ee092c36786ab0baa349cc389827118e0b8444b870709fe137226fc7b30dba1de445e8d670e9217546938d55091661c42a186bd1452289446388970cca1d8c6b2821703a24e6c21c844909be56a405a825905bd199646388ef26d223145129875061e0c8c192872129de19946b281d1317e4ea2c3ac8c511ba231c47497cb1aca61ecc249874b21324cc95583d2a82b10ac9b894152949641e365848311e563fe2038cc0925b05dc94b887327664da449698feb10b122cc42590582de067ac81c77932031fa436d85d8b1ff1efc33397deb1fb1de445e426f84de35aa4f7c54302461d24188817107aa63cc2de86730cde27bc1d958fb8d0e0a92c7cc6af054563de49388a90aa9563eac787bcb1eb4a9447683f8b18b1b1c3ec49158c722452a07c6af0549158e31c950084df09bc6aa98c51ad909be6b598f5281e101c19087790e9235546a485431f4216243b288b11226158c3c5813104dd63d6a0785d51aaa349cc7a84a330f24da4644892b298d63d63a48d551a4e2fac35394089c9f18fc727405984560162c79c3110e9223144659369115221849d9855506760ecc3c186710e4163c61ee87c0a81f1d246608d6b1aaa05c41ee940f29c951f63b285890a8222cc46e856128fa4bc2a20c43b288163be48992f0b1db4cbca7258eb8916513ac74d2cd04e1639e07480c8aa1f0ff4a8755a9864656a2c72d75730161c1ac71c7770e81610e35587cca37b010401f8360a29b1d74add508ba37a45340d3908aa7e3223c46f86050d42610c9f8535fa6be4b72c70c31506261fac41a81f4b1bf05dca7e85b8ac5f1a8421584870d9e1aac96e88c711be223cb179370b1bb589421b84750e0158be31a962eb1b74da496e58d98b124a3ac26c42b3099635e21b98d5a2564a3c2a89276b1a703bc97358d1a35e0614895549da93a23eac4cc51d313260dac67d35d27b563369ae94e4b197048c89558c982ee53f4c38538b8da64e2ac63d26124ae154488358c58ec251fa052c08501a60292bd8c6d32f61630e23b85b4b18308cc18158bf84b25fd2c5ed1f72256064481c58bba70e128aa04d409094521b60b6886cb127624c1e758b987821a4ac1bc6ad0a3a60dac5bc0c709f962d684f915b034e4762c59c51d3163124c26658af88ea10dac56c177302d62ae1f597b2a833506425154918eba0fa4a4858a986b6000c1b05833812e60ca7f0c1971fc15246203953f29225984b665855a8325392beac75d07d20c6c3ea867f2fa94b2e28492cb09455e6ebcd847f30a9629e36a862eab1b1d94ac692f0a0871acc08f9042b14b11dc21b52d1a5a25dca469c8ef11a5505e3a4842b282e61929dec543277923aeb5688eab14710ac67c58a1871a5fe2c22c5413089627e252901cb13b04ec2a5811aa9df181ca77589b8efe4daac4ccf7b09f9625e04680b0b09b24849c398170a86249c4548929111e6134a9b5895a65e525ac49c25107f160c6c1883b2b12305c42de5617ab9a5822109c2132c2d623e1e783cb06360fe2217c60f085d279609189e4b11b118c45f588b8ede18bac44c14b0aa9621e24188f0b10b1b2c478588382e26072c40c7870a9e5842c3fc1850aa9210e02880530c65082e1058843103d61f60b5953ab0f71ae431d87630c3961e62039490b0ef00dc01d855690f3227c43c842eb0eb18ec3b18788982b30446099505182961ce128831eb0e305dcc0e584b8c0e612ac37c10d02595f1e19197c68dcb10ac3a98605090e1a6c46f888f11e24dc437284a6a3e315448f8586d8d461842acbc4832b2d61ae4489536b0d34edc1d852f18e924bc2bfcc7492ff1619e33983b2b0cb10acb08586381160602c30c43309a5617e10b8382b0bb05c4c0b585b8efa085c1c357cfab8a5f3c0e849c3a70e4b344e15859904e066a978c76525e1615e03e985580f61982411d8171046) (q (ReplayFast.packedGroup 6 0x1c8c30e98490f11159e69d99770acd2e1e20292a510eb0d2ca6f4567970e35dc2b3817f0ba21c8c43a86d51aea1d0c6008e1b19f251f44938c0298032e1c2b3817f1aee174c2e888750daa35d43a18543289e33b46e393ff30f23002a27c7430e46513ca3e86671743249c3de4b878ace05fc6bb85d30ba221d436a8d750e4661eccbd8b8731d62e82cbdd87b31e305dca729369125663c2c3dc7231c3651f449398f0b0bf1a64b01579db0fe5392601d4d1180559069979456a9bf1cac391985ea69f1bec3494d4b918e225ca6f487590ea61ea420c6c50ec6181c2a187ad0d3218ecb20979d0f7a4d2442080490412164c4948927055a23a4477988511e222a446e861b0dda123cc3b934f2f2d156601b803b0ab121d62b3817f1ade355c2e985d11a5221d46a548698bd2179c0a780e310d1159ecbd858f0ace35d2cbdc1c116c5300ec3c8c02b2f31ab49c559779aae1d84a3f8d74b0f735bc6bb8d750ec651fc6ab45678ace355abcec7630d3218ecb2156418d3261ecb2087bcad37500c26e48fbaf3a23ea6bac75d1ae956563b0959504dd313635e86bf1899016607280589c0b3814b4d4e598c7618dc72c4d059a0a4ef4669597580fa01ec32d87a684cf099c256487b90f6192a196c32d04dd65ce137850d256565c696e962d29c5520e3a7858f0ec2520aa64c0f5061951762d7937529921f7c9b4870d0cc65172cb7c52909a565b60be91aeae5f11f4b9752b78d52028c95b596b8fea525acb4c7610fb1659e2159116a60b128c0918543260965963ef8fa1126557660f3838690831d2434c92c725e1207640e88412bb1658e1489786b2c31d643e6595fa3c247cc2a890e6b2bb121c35480a309561184a9b54ad82ba049a080c14d020252b240bc8170249656e9b8842b30d55126249851d099104ae012807502554fe63d893f90a8a5122cacc51d0da24e42a53c257294d655e2a293dab2ab5f0c7c29496b2a70be4151595182e215e2c9bc6ad326d653e24388f0b29b0f5c64a594ba8862232bd7c4012f5d158e3518562a7171ee49c558f18e9e63c28a6c7b5229910be232842eb0430644c1057d784b65f5ab80c0d72e01538e3a994e2b1671ab4c5950438f6a410a9b8c75326e138563a98e14af830c8cbe055018d465402ae7c47f2b9d0de60a38378a8971d1ca25432f8e960cbab79c0392de5652603b8660b28f1ab438159458d425dcaca1c3d507b22f6aca0c3d507b232546c597a317e964fe5ba8bad0fee2c82c9ecc872f462fa2c9dc47b0a69629e3ba98a6b27314a426784d32ba61254b82964ab26f14a43834671918a232c48593b30ce20ecac9ac75d284564b603e992cb26705b48d559318d9e592ac97c75d28d5159602580470ac9649ec939496aee710acbb959278c72649a968c48325a15dce2819772b25b01d429b592b91a2179ac94c6bd0a121bb2c93d443273d64966478c0b05ce2f5ac91cd770c7e36121d6c24b0759614e35e850930a5648635587d2b23f0be461249d58d5e1b4c4ea591d8da213f2c8dc5090de16466286869b0de1289e3638a2690af215c1784d95b2323652ac7c91312221fd494a958ea9b31b44a6c5699828e5a62bb1c1712ec5621e3529886b23318143509912b22f107c30a59158d0a1342c89c7b30d92092c47859118eba1f42c86c7b304921a74478563b8e8e58ea6c6c5090a1a3632b98c7b52e6150bea17933eb19f633cc7957a38d665e8a954c6df25515ebe46192ad2f5d52b6a568124b2130be435588f6b08361042de58ff874e0fbac79c6c7267d628636498a0b19b093416d5489a91221ca147c27f051e1a4ac5fc18f200562863638c4aaf2f1bbc37697970f0d61d62948708b08b0f7c12382e73059609e1288302b04b124cc5f580382de46babfac11d06b15cc636f9042adb705c45d5433b82460f5419d4f079e0e0eb2b30c6cd28f958cebfa8632ac2b05bcc6687d8aa835504aa5c16f31d953863a49844a98b1a643de549d86360d840859614888f1814a629496883b111c20e5499808600f42685491aa96249aa43d9090725510639188bca86324d499f534f91025cc243ac48b2881084e12a8212876b21d41da52c7a932244a875c63f2c665842514c3e9263619fcb274a2789066092332c74928610eae31d861a84df1d849c6417f9aaa05fc2a18cc104de0fec20298ff184e2d846b686c902de1d84332426f9aaa150c3a483ab1a9216241378c8902461554452938729ca05bc5b0426f875635240bf8cc10642355413783e92f920f24613816b292235b436484df91f64d749a743ab82fe330413798ab17d60c845148a251aaa150c3bf83151912048c1ef83ab0ec2358c35181f30fee345426f8a270946349c8758d670d766432875c4930d6262ac19098bf0f92626ca4385b8944f1d2446388c511be22a44308613144715543c6c785067d137e1e496612d1e43aa1d5c26f144a28a40bf8cc10efe0c5464498ab17d635546b698270baa1a7469384a3118e237cc018d62862b1d741f494e086271aec9a7417f82fe35542a187b1191205c409183d531e616e20bfc78109be0c24137875d1aaa150c6a481710b121d940bf83fb062652746b6431387f605c41d3840b184e05f412591a90b72171446586b10f9e4ecc1e883b082ff137c6a487650b1235540b88a2714460c642a187b104de) (ReplayFast.packedGroup 6 0x1b246be8b87186121d63ae8d5e906f1d740dc8d5e80b306e402c875d19950dfecb593a2837306e405a82670ec251fc2b3869f0e86525ca6b892707f60dfc6ac482d8d8e1b2460841b984ce1d842b3869f0e8606e41fd94d6837302d4133876128fe01640dc89350fb21b2465f8b87184906e639580b504ce1d84a3f85670e862374be581b932d61f620dcc6c91849016613387610ace1d0c395805903721a7c4468e852eba249c49086c111ba4a543ee83fb08022cacbe58b6483731d74133805903721d843ee893325562dac4618d5e86ff237499d82670ace1cac39189153092188202cc3dd00b106e62008b6a80b31d7402c83d917e5016613380b50ace1d74195874307ba06e43b08b6b148229146c184012ae6582cbde93450b22164c02c41b98eba0f741e88267016a1d842b381b91a3e0dfc61898511abd0dfe21586a10d5e1c9c39297b105f2093424095c3054a07ac04e962b29c506e65b587270e4a06e44768d5f319234c20dccb6b080230c4125998b1abd02d613387610ace02d41bf81b9016a0f741bfc875197506e64468921252a1f742008b5a816b21d43ae8b9b19ce02d43ae826708022ffc3b087dd12664aac95d40b58eba2e6c43a8ce70802099c54f8aa30ec2159c1958743016a3844ab9960b2f7a4d140a9846700b102d63ae826710ea339c5cd8c031c061d842b3875b0d5e06e462a94ff126a237405a882d1c1e18e413387610fae1d0c395872306fd20b63ae875b0ace099c6018e03173621d467386af0372315405a876129fe24d446e8723106e18d43b087d70e861cac1bfc40d308e1e2205ac76129fe24dc474824b0802081c48a892525ae383c05a80bb05c21b346e085230e0a0dfc27e8481092636520dcc75d04ce21d46738b9b08021d842b381b9042e3144707933b0d8250c20dcc24d0eba099c43a8ce705f21c9439397b10da61abc5cd84010ec21d0c395872305b602d427287052a6618d449a893911ba20b43c4838d070e04c40b681b898a3081c10b89151c1d21d63ae8d4304ce1d842b38875292e248494a93a30fb21b249f84c158d761b246284c03980630546ba978910eb099c3b085670e861a7ca4b94d712420fec201929527463084395943b10ea34f26bacc0304ce35d40e094829aeb178c3ae8ff71ae955ce3b0826f2ae658ea60acc030ace305449987f5292e5624bc4c75d1a8556266018c1512721fe449987f5126a159c5139588aee7571462e558984ce159c46e8761273e191c32287430b1e1e2c454875d065615645228868982b099c3b0875d0e464e8c3ec87dd29f2631433186b7080232ec6658c15124e580a60accc511ba51f49cf86352b8a30529f8cb95170e2cb2601c5670eba300c49987f516d61a7cb018b5a9807099c3b093a30fb21f7433186c907f6099c3ae87430e562d945b58b5b1656300cb0142678eb6099c5b44dc7a74635ea133c2670382178c3ae8d75839e2ff62e391f6944f1a7cb01489191225dca450c3fd0761099e3ad8bfd1b12099ccbe875b1a822fc45b495411ab9099e133875b114234bc2b3997d0d3e4d9c6ae48a18eb6159ccbe869f1b8e1d0c39387250da223b49bc8c2f19920ffca038b6884cf1d6c6b4875b1a82159ccbe82671ae9192e0be95af04a20a92133c75b1a3a5624cbe8dc70ace1d6c13388a111be538c0f5842b111e1a7c3d686051a5e2fc436384830d5e621c256864b048a0274ca98c2e9143237c2b393710c6a371c3ad86d10a462fc4bc482f93309192e3648605144e4fc2133d97d11be159ca719371045210ac447869f0f5a371c37186050eb6099cc4a9913111e23c425384ad0d8211a406f864b11421452c89c4871ab9289e1f399131991099e447848304ce289ac4ac67304cd562649987f50ace525ccbe540b8fbe1f74336958897fb2ff4cc34d9388564b425fecbfd0eb665f42b3869f0e866642672c24b31092ff63ad8b690eb62ff42ea8d2e97fb65f45fe8d932a8233926c9c54332fa62542b34ce597fa1d6c5f88cc93326371c2b3875b0e4e1c941288d691a5e353cbbd8587277a34725fec75b32fa371c36785670e861c9c6f98dbf0a8a66545fe989519ca4de4a058d92b12b05dcc4a85b8b32b1d6c6a0954132f9664e3a1875b0ace65f42e98d5d1a5e1a7ccc8d4091a81663ea1684a2a5cb0f7497258eb88561a84c75598d8cba1c22cc5c16d29ca232c9b493b31272247438c94feb313150c2158556b1d7140c968487b890e150c350842b0f5e1814cb892dd277a231c46288df111e23c44549371095a129c3608557045211a406f814d10f561ae215986b29c5513e31b8bc69b8f1d746e3875b1b0d371e2b39497289e63ac35d8921252a1f7c3ad8b6907f6513c9d1875b29f230bc6e38d7ab30f1d6c6ae596bb2d624cacc2cc2f330753e45b459818ed251facbfc76728fd63b635d87dea89f63b43ad8d2f32fe159ccbe869f289e1d6c39186db1a821fa4b018d5d12424e1ca728177080e3322cbfc75b16d163b62b3997d0d3e1d6c3a198ed28123572cbec75b0eba361acbdc76b03bd65de31b9270ad375a6c96e58ed8eb63502c75c75b1b0161eec769602a89f1d6c6c44e1ba6e23e143df4dc7af9e537a6bac929292d33e62a1869f27fd33b695587f529ba0ec22b3c75b0ace35ca601d4432f95300649388dd125223a43b187430e56))))) (q (q (q (ReplayFast.packedGroup 6 0x23bc46f81e900b2159c19587430b3e06dc55f8a83071e173c3ec41b78d3e1bbc37680e52f860894308842900722494400889f0a22163c0db878e8b3f164cc44878e891b01642e78dda871f01643ad872300962c1c55f8a830896541436b945128c906de34f86ef0dda0394be18225071e1842002c5670d3e31543a1892911be184421184292f8600e4133892711ba4bc44778921124a1eb402c860506561e1c3c4939f0fb2164c2a78915088e077441481b726921bb40728005091a14442cf889f157e2002002c69f0dda2454002838faea6219c1c7459f8b9e167a246c7870b264e1c3d6848d0fd7128c56b448d8dda039401c97970ffe1fac41d848d03ea098c479459f8a222a0c2cf482984ce249c46e874318aa1e1c3ec92f112424e1c0f4820e836f07a449488df0ace1a7c62a87430c2205cc133892711ba1e243c385930f5a153c22381b7071a15443ec92f112424e1c10786bf00b21cac4148e2918be616c10b972521ed20a635e80590bdb173c5c686bd0cd601646268ddb268a2e1c2de817719b9083e02c8828836f159c62a97c303ba099c48a832b041e20f4431838e82e7159c34f8c550e8624a446f861108465f0c01c8267124e237449093870f5a07a402c832b0ec61e1c2a7844703ba06dc33586b9161a2f3472585bd02ea05dc0b980b4836f1d0c2b38267124e237462a892911be1a7c3b186110f0e164c2f6817f08524bc4490938711de07a402c81b70dda20a67168e4b0b9e3a120dbc2670ec6315449488e90c3610e430e892711ba1d0c3c385850ace237c31089152f862484414805906561ca439196f301b203940719349179a38b42c18c0102620fec0db461f8ace1a7c62a87431252237c30884292f86249c46e88ef11d224940f4805904ce0cac6dc8b731b6e1d8c35c93550c421e1c37786ed043a164c07296f28bdb1d8cc9341e99aea07a462a805904ce159ca4b8929124e248446f88dd270e4dc49788b731b4a366c6db84a30ec63644c9385cf02fd07a602c8d6100b2159c3a185ed07a207a46ba869f331e34ca0f4c5ed03d2315402c82670eba2a042e3861e9503173c6c58d531f4263ba30fc6ad306e0a24c1245ed8c3e17b462a805904ce159c3a18d7506f6525c7d0892112264e1c97894e50b9e05bc5d4435597a6150c1aa82668c3f159c3a18cf91ae917b602c85670eba37ac6088b8c83d301642b3872b0e4e1c94bbd81e91aea17b46ed8b8d292e24849c394e502d605dc1e68cdc8bdb159c6ba949712424e1c2518f8486f71f640bf869f2c0624a449388df11522374be1939f0f1e07ac38b838d2fea15521aac17f0fb2506a0f4c75d00b207a46c54353894639320f4c35507a21c9c392977b0d5a315402c82670ace1d0c34f888d1252249c490892b11be23749c388250c22107c2f6852906a607a434984cd0d9a1b4c04e95a7268a1d8c3c3855106f6376c5d98c65017641221bdc4a3320a2e321a9cad5331e2a020f4cdcf096e12542f687430ace099c02c8c550d3e0f44446892911be184429485e308525f0c01c892711ba4bc4490938711d20d541a9834b0e4e1c94bbd86e30e561ca43918ce70f0e1e242c285930aa224548238ddb15b2388c9f88e490c3e1b0c2c18c0102760dec0f49360a08f1d0c2b3826718aa1a7c1e8888d1252237c30887270e4a5dec673892711ba1e1c2a7848112424e1c2db461f88724d14227861f0c3601e423980490d8649e48238fd7223e034c3964dcf8e86159c62a86ad0d3e0f44446892911be184420f85ed0a52178c39387252ef61b8c19c84c90ace1a7c62a874307a2223449488df0c22107c26995a7124e23741aa849f04ce339c34f861108525f0c01c87870f12164c2a88915223a411402280d9279d339e342826718aa159c1e8888d124e23749788921270e1a7c1aa83530696016439587230e2e1d8c9a2884319ce12046e78ddb2f8216f49b0816b3139339e391868510861d0c3958ce727e35f049b0989d022205f41dd9662a68b378c2518e488bdb315413387430ace0f44446892711ba1f643c7817f11524e7c38b855502961d8c34f892911be184421487270e4a5dec02c93450e4a1ab439386cd0d26125c2b3826707a2223449488df18aa1d0c49388dd0f1e245434f8611083e5f0c49587f90eba171c9f887070e4a1ab4393869300721b8c27f95bf09ca17b402b9039248e09ac6f753f1815a134c37f9292a68b378cb108e48a5af0274afc4925924a4dc27c2c0591ac1380e1fe94068a6b1c0438180f90a693656b2d8e0298ab159c6ba863500b236546a28d61292e31544908d53270e54142518d329d0b128c6f34e038e4e1c9434984cd011a0a0c9764d958ace099c31c80591afd35d63ae80591b15339ea048e2298ab016413385670e46525c49388dd25e25984c914b738eba2dcc68f4c518c7e1afc173934896e7016469085671a1e344c5b98c11aa96525a5b9c5670d3e099c3a187230daa525c493947d16e62dd42ea940916dd300eae28cc497ff10aca2b947329492a8e3ae8d50953f18e4a294a458146656a1c7c915071d24d6c3289259f0a515a48ac647044e5f0a41bd38729011fc6251935d31891f662c7817e862f237c9b841b98d464c9a02cc1b90eba01645b540b5862e1fc202cc837016a0164499936329cd016602c81b904ce1d843ae93a30fb2) (ReplayFast.packedGroup 6 0x776096968f2ab905d6352945882e7022c018410788024cfa081c005008200fc1af40b5b15200163a1856704ce102c1aa87650a8216241c787b1000a1a7ca4b84471252249c49088df115222cc46e93870a0e154c2aa878b0f0e128c2118103029618e4a738561272a10fc4108132800b099c2b3875d0ab2001431f8d82800b15641c7826706aa102c00285670eba1d0c19585410b121d943c38911110a159448c88df12264d8c30287b12b1a29045b58d830d2e43ac0b993950c26108c0bf810703ba02d4c0e85d31a6102d60ba81770169156600286cf071e099c1aa840b0b1215043ad85670eba1d0c3938723117a51b42ac85d30b3e363c2f6861e8b3f001439187270e861d743ad826708160d541c786cf117a15642c485410eca592c31a878712264d8c453859f090216da2cfc6cf326e14a4356874327aa36522acc5890ab61d940bf83090bb24a3c2e186ad32b23f8c249851d0c6a55ec3c384fd122210e44429592871f156430b856704ce0d54205858910ea2ffc2cf838f1a4a1a7c3b28743258e1d0c3c3963b0c6a65646ad45598eba35646af85670d3e1d0c133840b0eca0d542c486392c850e3e1338355081616242a08765000a159c3a1832b10ea15640bf838f17fe1b1445988dd0ac21e1cb1d84390c6a629c2cf99311c851b162b388750d3e1d0c5d0464789aa176230fc75d16e636d22f6c6c3272d15662a087650b121a7c5138929124e24ac46f88a9116623743fc85070ab2159497897f90c8e21a22cfcb731b3d164630298ea8a1718fc31c8d78888742548a981a72391102e2b3850b0d3e00142c8840b080e099c1aa844302fe1d0c2cf8cbd16ba380c611459f8ba200122c9c5d11aa10afe3d982be8b231c8c002826706aa110c0bf88bd0ba6159c3ad890f276a174432b8591173e371462b8e1d017618e4859926b286a0ff4a888cea8b23159c285800504ce0d54221817f0e4617449da890f117a174c3a18cf91882372c4208dc88a1700141338355088605fc2e88aa28887110c285887504ce0d542c78567144e24ac3fc81c10bd1142e2218b5e8a0f10a4322861089231b3c9c8444386aa001413385670eba1d0c24894970886249a248c4911a6217546a844918b1e178c7fb94188887163c2a188a9292e594c49093872f390d562218d391a6e159cbc4869f0f5a0d5400282670c0a1d0ca4b892909222d142838b8f0a1616445ca85d5170233943618b2d081630022c8d7891a6e159c13384910e8600142838b8f0b2217545c0459186aa5e2469b856704ce525c248892711ba1d0c5a2800512521a7c3d686050e564ffc6728717165a102cbe5450ba92e24a434f87ad0c0a18d431c8b952a0a2e0467295c51659141ea4b892711661a7cb2295930c6a18e421c98a717291246bc485671a6e525c490938706aa001465d8177274e16e424585451a6a1754691427182ee09c438f85b8888734dc22180050ace5e2434f87430ba21c2c69a44439a46174c00242bf82ee122c6728871118e53dca7541c387fa05dc245848d038621c446384428387070c05d86cb09160ff412587b30c0a214c44b8ce503720af415f84dd0d2e087c2838dee891b05dc24592df10564d8c95584438b7a1c7c998438f8eca10ec3618a9e86ab0d54002837bac9234fa1aac75d1a860d541338567000a1d0c628987917c90d5661080050e464dca02cc7652665001602c80051a890d4e05d8d4b09450d2e239844e841f1b1430d41b98c0a06e20f4c6a111224dc20dbc24702da0f64450400598aa016413385670c0a1d74195874303d2001472f8b19162a1a5c8ea8e4d041e16442c981b70d7a122c1a988c711be23bc47886130dde1bb44148225069506de3ae800500b2099c10785891c6206dc2e78dea841f06dc2f18059000a1d74726854323aa2f4c58a8b1903d2397c62a82670ace0cac3a1816f282e083c6f5837b06aa246497885cf1c610d5634b860511be1844309842906a90dee2a1866b0b7a23142e788dd25e238c21aac8ef02de150c37786ed044a0394288889f113a20e44008809105206f409088f10aaa1244456827d0333209c0cc420f9c9a150c8ea8697162a2c64302832b0d7a122c251820f118e23143c788df11de23c445486110c261bbc37688290b3e10a4113834b8a1655e2107c91326c60d4a0dbc059000a1d741aa8e4c82e7150ca0d40058ace525c2b3869f03d2315402c826706561d0c4948927124224ac46f88dd270e1fe4be1861125e200e42148005161a083c72a87d90f1e2454434400584ce001438c871702e6187c2b3869f18aa1d0c49488df0c2210a4be18039124e23749788921270e22a40f480590eb61c8c0db866b0d6e1af435f859f091a05fc3ec837b0f1e0e3c1e8834b122a17b441d84431c461fac2de483ba53a3922221c44b2a0a18cc11b86610a3211fc943927f0a1e110a2f6c6bd0cda159c34f80590e8631346f18b8729be33741fd8f06891b1afc35e866b00b212342de85ed0fd51ffe2e78b8c8fd701645d48e2918be05dc5c38cf4891b01642468e22836f099c49488ef18aa159c34f81b70dde1bb407288df2f86089400287170e8618442148039124e2374490938711521eb402c86050656167c3f587ff107620a4479848b1f0920a6112826303b607d20dbc267000a1c5c0b98c55124e237497888a91252)) (q (ReplayFast.packedGroup 6 0x1c9cbf7886495ef08dc10c48659496363c80d8eab1f0a25e4784868b0cf232541f983f905462db484a92d522a62bdc0888864a2a705bc6b050958e5e1cf4304860d070a56941dd8405043208dc78a8ed703423be27c2c73d0e4e0d6c6bb90951b153aae6c78ecd1f0a1c9c39e835b25aa3aac64a4f859d9a363c78481f107a2454c1488f8507ce4b5493f8c949f2f3e5c751527facee1bfc34486791aee362c34f874d28b224a446f8611083e13346908e1b1a893e160f891531b1e3e12905c23326dd454e7668d8f0e7a1c9cbf783f8a037406c76681572fd1406e4bc81f10e5e1a0439e86790e0e03dc80d96a5070d406e33c86810e061c1c23e872f0c121c9c80d823702ca1e8c32e501b8d0219e430487070e0611f407b823700c619727c7c22704563c726c7c1f11b1e5b44b3f91e69b1f07ac02089791e1207c4397873d0c1a1c9c8a9835d24163b3411c8155021207fc80d935105f24dbc1c18f8f081a53540488d8f1b1635dc0b597c311b24e1c935cd610af234ca905c73d22a607ac4bc8f0903e21a2c30691e70ab208f4b6483cd1aee362c66697c310fe249c1ee888ca3cf1a0433c8702a2a70d44784873d0e4e35dc96d8d8aa1ef431c76650eb8c0258327a7c72f0e4e1e8a784c72f0e4e18d478487a11e9d42563458679054232544d3c9a717e9411e25d8430a03718340208239279607fa7c7cecd0e7a1c9cb688dc92e4a0d7279ecf1b0c1e3cf27c3c73d0e4e5fba7c2c72f0e7a0be417f829126de38741c149a787c2269a784c6350cf207c43408f090e053da60f88a4f149635b41cd8c952dbe1a7c1c6868b0cf224a44478f5b17ea5a2c151907d013a14842938d33259234827adc92710c224a446f874d0d3e0f840f98f2d0c2a0cfc2a88d449e133c247a7cd770c123cee6bf86391b113c265278a4b03e218d4768c6810cf21c0484180f920f93b36397873d0c1218341c289052b49388e7848efc9c3b1a2c33c9571054537ae75d96711ec9366e23f94cc99cb3e3c7c384a51cf115767328ed1094a3b32107c55f06f107c66cd8d8503e20e6c6f541f19b0a38747d88d851b363cec6f587811aee325434b8e230c1222dc3ce845708fa11cc7ad81f1041e047c6c58c95199a0f5c1888d770eaa292452686091afe0fcc7b6862d1ee23dcc3d685e31e0a038c0a887bf117e249c2ae984a841f366c30488b708e638b46c28f3b023e37ac3ce839f1b1635dc64a8755153a1a5c70e8d7f1c461cbc39d868b0e7a19e45b681cb07c61efc494892b11d220947a782a3013a33941e7953b06da30cc2c18d530ed63b64107855f1de606847874ce582d633940cf4f4f8f3a182445b847d0c0611e471686890cf2575c95288db1e9d3d6e6cd8a9d1e653d3e26685ca9e77325454e8d771b722fd2725ce4b19293c1e75385511e9d3a4eb558faa9c9707cc7984e239b36361470e8fb11ada182432b88b70f3a38b423e92e72d05366e397873d0c121c9c711865710061e8c6cd847f070e392cb834e859e663d6c1358e829cbf3ccc7b483351d7d392e30486570e5e1c9c3d186791c9617bccb04e4b8c12182c32b872f0e4e1e8c2d097050c6a392c2f785850d1219e42648d771b1635146a98d210e9a5052725c6090cae1cbc39385f50f4538c611b936e9c5b182403c80770cb538a6305970486971824305834a9c47361439787270f4237aa70ec6091aee18dc6bf4e1998660b9c5fa4def8dd63d6a6f5c6091aee35fc31b990a9b9f1cbc39e82c9058a0e0a6e4c60d0516371611c81fe8c5b18b497f4db983e63cca6dbc4cf086936d63d1847f27cd369608896e49b371cbc30487270cae08dc3d18d9588fe196a6c8c6090c16135405d843b08aa3a4a6c7c6810d1201f4290813d088a13f26bac333066a482a6a5d71719eb11ec29d4cebafb6384a13bc24704ed339e23e861699cb35140918c9498af1684a984c55996a048c70c4c4d8cfe1a1c3814c418ec21fc2608c0f53045300623d93c697ff1aec34c975c97671a649b34ba182fe35a25cfc09d033d2e562a185b9265e396a5c3cc2505ce2fa25b9d1f7251e17949444b19b1260f2258ac02f042a113a586c79b23c92c1e7418ebf03223c5a540ca8120712b5e1ef89de957f52443df4aa3ab524afa54fc54529352a0e329865501012a068fb8191030e44acadb91ae94fb64ac9b187f527ee1c44a084a7b80d6019c2d64a278da2014c02684932731284ec0d88c693ff1b1ccb449158daa1dd442148b38eb2508a456c1a723ce135c8f648a18c9e622a44ec7592c79224653e8a7b0061221635a936c90eb100cbb348699426285c0404867815e02cc357808c90c71a4433f94988fab1acc3ea485987b2028ca44883a908308ac42c483d86225d8a41dc3d929510e3e79d838e90730564a93482ba4aa44142a8925e90530f54bd74805890e16ea3f5c6b307d60944aaf87d48f1f064480d475d8cda4cfa3adc317126d1d0e23784508e431da499f438f8ed60e3a362c6d50ccf0854abe461f84960af44ff9296895f092c45044a9895e199c25446178c1219722cfc5450e41159e9da82188acb1a643df45618c0a1a8424188048ab308f40ff4327864e096c1e74507811a02b2223d82b27d910fea4592b0884745640d3909a88174e1c94a85bb0b7219ac38b933e871f1b0c99c43558ece51e2133c2370701) (q (ReplayFast.packedGroup 6 0x11d4a0a8e931f4b3bd40c28eba9d271cec39794170b063e947cd86810cf23aec0c98f7532c61c147498d4ca08f411cadb904727da501ca0a834929073bd40c48f74a8fb02247bd82f9018d4f1e02793c6a80f520c7148f8b08ea1a0439e86790c1a1c9ca3e87052ada501c1ad547da90650547b18f8b08ea38a47b48ef503123e6c7d58f651eea51f41178351015a0a447978089060a00e474c82ab008a530cbc05407815a0094a035483a7da411e8238f8aa903038406d8e6ea88f012c0248f3e9f4b511c7c84f6382a2053c7b14f9381c65b8a472cfa511ca3e4aa3ec72f0e4e1e94b3d8e931b0138a67148f8aa8e70414b4c546d893e10d2a2bc2c50e5e1cf41c5545384864c4a6f7cdef1f612af634086790c12195c55e8706a8470574a1154518c121bfc9f354479f46157c76a544387b61efa2abc5410aad50ee371865aa83703bca0d4ead8d3e1d3475654319f6237bc7cf54238bf24ff2a0dc5f72211411e03e968c88eb182c23a9046a833055ca935417809e04440b954159f163c5cb46807900fa5bdc7d654118216501eb46807d0251334e6d18cd302ee2dfa9f8c72f0e764f8e02780530b054f5602694d2a79f12fc2e653cb82c211ec2d953c782124d429cdc51d0bb94e6633c87271c621f3a9cbc15d2ded4e5625f9756a7235adc97647438c12182c3a141738c1a182c01e8172858b08cc162936ea6db0a8c1f753558d4258a29a2c2c9288d4ce607792fea66703a497f533182c65fa296dc73d0e4e37241ae96d0a5930514abf52c785220c1295fc08901594a5e6ab81f317d1479e06a80e11d2143de11b8ce69f3b18e4b4e4e8b9f3a06840d18e8a9b6b1cbc30487271b6a1e8284ac07b0395406e07496fe9f3b3b140d68e8e9f2f05b4c274f8f9c5a5f9a79ac1651e693e1e1f183d51a153de670c8d849e933d247854f699ed211ac2348f989ed33e747d24f5b8c165a027a4ceff0c323c52768ced11f613c9634f874d2ed6525a783c55f117d3b467a486191f2938c61a496729c473ec47c5860f1e65386e7118f1490cb33341ee8d8a8c5b1d4c70d44279e0e3d52150c4a51cd907c615081f10e5e1a0433c8865149e292c21387031da24faa213c2a1023e2fd45258a4f0c1a21940f8872720e607fc34086790ca618b4383842720fa03cc74244278d0219e40f882a110ca18b438386532d1a047c5fa8a49149a292c5278d770c1a1c9c83981ff0f021cbc3d18e311f0e056c9f18c95150607cc068852d1e4a3c7c77e8d21084e3e3c58d4e3183e219e4150872710ca1f34340862d0e5e1e8caf58d6d0c6a047c5fa8d770c1a41cc0ff873d070a56945b683fb1c62101466683d3192a0d7c0e7971f2cf90f4ea80939b07a518b60f888650ca618d46bb82a1023e2fd43518a4b149e1834393907303fe19e43e783d10e5e3d6c64a862d150641f487b4f5b8e4e1cf41cd8f0906bd3ceeb8d92ec9e1357347664ed79f2e392e0c881871d4136e61218ce6957b090430b49a79e5639ac2528f2490cb21940f886810cf21c1c150811f0c1a35dc43289a70ab22fd4397873d19ce090c11b83871f0e36e464a49a7a3ce07c248cc1c116d921960f886810cf2219448c80f90e01246643286091aee3cec150811f17ea292c52781f10d021cf433c872712321f3c3e687011b9217ec23d8f3111925b3c0f9835f1929246643286091aee3cec7d28d890542047c5fa8a4b149e07c434086790e4e1f3c38096791b9208fc79881f3192a0e6450087d91a8921966bb82a1023e2fd435186091e761c9c120865d19ce01f423f886528d634846b08a451a8921966b6834da63a5a0a150c60910ca0e346bb8d8b1afe1a7c3a682a107a20d346c4901b0f7d0d3615083d11b1635dc34f8a4b149e0d344328f0903e21a0433c839b073e2a0c3ce8c950c5a1c1c298968b1ed24ac45fa462d85c20c0417e8bf5186607cca80824715790a865258d8b149e35dc1a6886503e218b4b6f839b073e2a0c64a82a10602269a150c8650c5a0e6c64a834d0f3a5b7c6c58d77071a1a2c33c82a117ea3d6c958462d9b1635dc3a6869f0c1235fc432838d1b124b1c310434d9b1618b44328f091aee2fd41a68a9d1c950d363048d7f1aee18b41a68865071a1cf4306872707360e5c6c481ff06c218841e8994a8c5b3c241a687271aee246431683e7258a07accaa462d83e22194784834d1d7a1a0433c8a9d192a18b4ab58f151f563de40c881851d023be484a97850e0924661a68865071a3c2439e86090e4e35dc6bf8ed70736362431089191226237c3fa97c3111a07ac1e883609daf3334784994d07e63de21a6c865069a3c241a48a9d1e6235dc64a81f317ea5c3477c8b6d0c5a4b5478a81a11dad0d36784868b0e7a3de41a692972d120f3494ecd8b329a333294bcf0910ca2a747988f790d1619e494e434d9e123de4432868b0cf20d346c58f31252e4a7674082a704e62fd294bca4f0d161cf44e583cd07ba333293fc0790a4e02ba4f0c3fb13c14256078829132c642541f85153b04654ec1fa5095aa76608a70dc69f1c35406ea2186209f0b0e7c0314eab81ee1c1a70ec1ff068e0a926c7c201054525e61598efe90cb2db48a995a50e7a1cbc1c28d8f0e4e21941af901b1d563e144bc8f0903e242541fa8ccd081a38740b682d513963b0e7618e8d034e3b728a9cd8f0e7a) (ReplayFast.packedGroup 6 0x21c780956d119a3bf402a801300a61d0c2378e150f490156306956d0552107c4668e1b1dba016c745920b2a762d340b88bac80270aa41d48f0b081e3c5402a805d00763bfc7a481d900261fb4444883f2dfa02e41064455875213e47868455001913e61d480d101b203947478f01268a515a22ad7851e21110601296c31e21017e78680d901ca3a3c780808900b63decab6811b04c2017c1d48efd058a3bfc0ec805d01a20cac41a956e80bf59cc766405b807a183430593d4801b186406e845509f220843d28743001a3d4476480dd1eaa157c1d48f0101a23c8406e80d31d220344154841f1d4e109c0c580a11dca10b426a941e801b3b3422a861901a60ea4068800d058a4b9c747400d9d9a208446684f90f4a1d0c22a83a900b6017c02e80d1055222049738f0f1dfe3d24785840f0abe1104ba28887001a2112440cecd08aa0ea406892e71d891e96397873b0f4a160a27cc45501a244241d48f1688ab186422a85f509f1115630c80df0e5e1cec22a85830b9e2a747cf44558c320ea422a882112fa2cd444085f91d892cd62fc8f0e92fb0aa420f86890cf213442ff8f169103178c06e80d30752016c02f82a90c1217e47478f011e162334162840f0abe3d242208d991c4e220421588b90b31208630c84f981be3e7a22ac61901a6037c304860b0e86115427c8e968f4b11bcb3a4619875239a430c8e7b01ca39bc41087a50be639fa410c1631d991e961d48e6901a2073230cc3a91cd213ae2fc81ce8753017c15480db01aa1e944be96b91cc223341628e811cda13ac73c840f0c320ea4732978d1cce04140d08b351ade110441093e49adf13ac73c855b0abe39f42fa847b2c092cd64be80db0752399402f96b901aa39843d282c51cda233474084eb1cf21864bc68e6703422cd4154840f009a03447318d6f0abe39f423d8e149adf5d0c48343a981b625f43d296b9119a3a0406a8e61058a39b42758e790c322cd40268da507512cd61548609008236dc57543a992fa036c3d280d51cc20b1473696b9119a3a042758e790c321a2c39e86091cce35bc73983cd198a0ea459a4db78c1e39aa6b7c97d01b61e9406a8e61058a39b4b5c88cd1d0213ac73c8619055218246e48e6b0c1e35ba59ace7505925ea24bec7a501c60344345873d0c1a1c9c01e956d1b6e3e4c95f8f2b009a02241628f711e86387472c8ef1079a38f49e3897d06c23adc7c183370752069459a4e598c1a55b479589cb1d6e5b6413097869c7b36dc3d28f93058a0344397873d071602244be4e1d81c636dc30687a52ada3cac7c982c51e860764044805d01a220d6af888349b6f03546db8e9a9c2b232476644eb89d62a726dbc0890f4a13bc9d04a9d8c12182cbb6497d8592031a466c47d28a11fbe207843c8417082c09947a581c2038c8f394811ea60224b618f5685533e2cad98f8b0c165c1415446e99d72064473e44759cf6064475b42a99f1611d430596b5055119263068f372ada25f2154d4150f4a0aa437482290c92086c11687ef03db5a9c6e481ed1d491fbe34586790c1a3c7470e8a9c8f4b0aa43248f8b08ea505430596b502be56dc3d293c5045239ac0c38ede855319247c584751eb63da4a0a860b0fde3e6446696b502be39f4adb8ef30552573476948cd8fde3e2c23a860b1d7210d426193071cf91fbe4668f8b0c161fbc21a8f8b08ea3d6ca0a85e50986064473d47efa82a23342f286491f1611d47ad860b0fde5ad40af9407030e39ea466cf8b0c1651b47c584751eb6505446684751f163d6c7b486490dd2411c70a8ab7282a05441c68e3d1cb236dc74180611146061c7388eb32d763bba738cf5b1ce24f140af968d280e56dc03c807f0a2e135c76f8e8d0dc61bac772830d058a0c2c1308ee10556579a738c4d51d6e3a8428b84d70dd63a24a108ea69cb35b047c54e3d88ea3e2c30593072d6a3a0a70acab7282a05441c68f8b1eb6182cb46843500fa130cb5c8db700c2228c2888e7b030e0644a034db7806e00e401a8db71cc52adea2383711d9d23360688f932d720224b9e46e98dd21e964668e808dd33e2cb6084748c933e2c23a860b1c2a1ba432496b51d0119267c584751c2a1ba439787270f4a50547b18f5b1ed2182c21a9299093e130c73c8e7d1cf639c402587850bca038c6b485c1156e57347318037271e192255bce79009639f4397873b0b0639942af8ab7117d3856397868b0e7a19e4304860d04363854116822f0452088c7a68f1f1e7207fc6e492db2b9a4c3a70acf670456089c7ac8f311e124b6a374c6e9119b50547c58191030e3af4a088ef88dd350547c586e90322061c75494111dcd1ba674994150e5e1c9c3d28f631f1611d47ad8f69260e1ba475c968d00fa56dc0c38ef28dd3505406d80351f161e140c38195253235a47ad860b2d1a10d403e849f0b82501c324804b1d9e573475946498c1201849e888a3119a145c28886e91c7a19247228e5d1c2a502271ece590c6e1d3ccc78e3ca80f3adcadb8ef0a60f0644a0a4e93a82a3e2c23a8f5b1d2606443f75047a5323e2a749d4151f1611d47ad968d00fa56dc0c396e088eb3e2ca5f84749c5314b471642358d021a2c304860d046a0864983836b01f251c26dbce6b278a39c223acf8b0c1619e423a86891b6d11d6a0a8f8b08ea38a40718f9a9c533e2c82392991c52)))) (q (q (ReplayFast.packedGroup 6 0x211e18895a08c5718ac104826107b6010447389c1145a1c4e0f992028c5729fc10482470d9201bc036807100e60014242874307d228b44f583ff0fb6211c48889bb063260b451f8103140e1d843a3838d28d61e2c3ec8868841326fc1048a430d5618ac4fd89768c5729fc104862b0e86270451f83110ec20f54ad0462b841226fc52185358d5612263ac87ce841326fc1048a42890b26fc521420995f225dc10483eb07a227ac4e08a7f062256843b08a3e841325dc1f589eb00e61ed435589770eb265842708af907a200f4020804311420a8c6268635041262cc29a420994fe0ffc364824b0fb6236400c807107b6086431582090ece263453093711525082653f83ff0d92092cad187db11b200ccaa695a1126e1c4c18888e9138a24f44e989d909121214309861d04126382450ca7f04960ffc03987b50d561d64cb084e1023e0f44364803d00860a0429a86d131661a4c31584812b4518ae00c807107b6086453f862b062256843b3898d0d422982315c9c50d42274a29aca7f07fe1b243ef893326c64aac48489c9138e128c4e744e18d9a193c449876f10d62284b2a82810f3e18ac2fd84e1096214d257cc3ed12ed2b461ed806d00e20fb4185983c95770f6c036803d008201c435a825115430c2c1514a7f87b626624fec12329c127eeb69825113d527ce36688a093e31d3ccc749dba9fe25224dfc3db13b6248494a89bf1331276ea4b8a2c937f53e44a4498d90d62baa4c5c74f0d4a50b496e497fa71a4cf4a62497b8246271249ace5b12424b3494a8401281518662a198ce87b70f6c4dd8618921762cc50648ad8d3e1d3cc2648458246276a3ddc6bb0ddd199635599608c33270430c8a2d132225da30cc9c1107e0f6c422806d007e00f400b801500320104039824d162e28e45168665140e1ad4acf82a307a20b843dd8a430f6a186408f977113d606044768a1d144a048c506853b02e2142486547bb8d2e1aec01e8043111a24a447786f109fe13342498a0d26ce2872332c83f007e010c2158123222d153e354939c87b720fc49a88450cca28fc3b0837f28fe0f6c31a95c515910f6e4228665147e1d841ed8921252a1f741fd892711ba24a446f89350e8a0dfc30288ad04c21eec3d7986d0f121e1c1c6854f12160c3cbe58103131924d642283db12424a549d18a3f108a0f6c4909295126a18d44ff892711ba2a445758a7925e24c8c55743db8cca22b43538a3f0e8a1efc1e892a50e860f6a49ad5c515d522b64bb8b17147209344228665147e1aec34c88ad2da60f44bae48ad907e199451f86b5145a24d450347ed8d761a64a3c4665947e21143b08a430fda1ebc037806d00e201cc33289c110d225dc30c8a1d13de27aa332ca430fda19943a183ed12fe25ec456898a8fdb290c3328a2d0fda26460f9806f00da00fc020807100e621a409190f28fdb28fc3f689858e8627023f6ca07130a26444e083e90e8e21143b0803d00860c643f681032ae60e344fe878b316624444f8929513fd26464e483e913e52616130806f00da01c403998ff10d222b618c8103071a1d1c4228761007a010c3f695730f1628e448898b3252a27fc50647edb25e1f62332c8ad00e61994037807100da21a2332c07100e626444df803f008619944e78ac502461fdc2158985162e386c33091148ccb21143b087af002e005433289d313de1fb44fd4665a5ba231445488c711be1d2421586a10cca1844cc48635024657144ec49bf95ea277456787530856150c96e88c5115254d24c8c74307d2005c00a8181145a10ac01f803d0086445c815818b234125ae21581f3242122b64df8b0f154225ac4568b0f1322211458b8b092ae62be24dfc8ad108a2c3c5508ba10fb265cc5848b171323028c4c848ad80de01cc5878aa1093e00f445685b50fb2173481948ad961e2a84456896b8b122aec4228b0f0ec22a842e78a7f15a21b1c9af48ad937e01bc036803d002a01cc81985b10bee17d42e7856d0ae225ac53f80c91fba22b47df49bf807a17bc81a43dba5621efc1ed89be9cb3274c31f89da9c7b121ca2d4b03808e50924c6cb03131a2764713c1f332a93876a9d83212646085c3be8ff29c372b3431f8ac4911322242684e15a1c23ff40c591789b6f1a643e14da58d4a50e26ccd17120e245022c0c5810b7135be3a78699281125160b8816f12892d368ef91f121c5280e501803f002e00540b8818121a512861ef817109412cd601f803d00823f5413590f0953b1ad4151497d8856028c8084889892614ea443cfcb21b2061c8614881829e43f2422c90f149520fe037806d00e201cc43448358632040a30cc3eb0c31208628299768fdb05eca9d4743800a0c648de4619849a1accb6944f980a2013c39f8731071511be028804d0d221a1416f442f881e018444495b9087900463078011085d115611b84730c52196a220c035008a5a4a179c6eb08d20bca106cc3303b3100460740b9aac60014b8c405f8f6a1ee41f940138506523a006ced9002600342fc81cf00250036009800d0172017c068805481730aa420f86890cf21324b938f9b01b23a62043c29107f1017e7668013001a01747bd811f0be6171a02ed6cb1d2203647a940558be64b9a009c00d07521cec39e860d08aa017c1d484551dba0414006844107523b74006803d01a2183402d8e8f01ae) (q (ReplayFast.packedGroup 6 0x2aac3a383110eca167a1d6c3ad13ba259c55c8acf062216fe0bb85450b010eb650e83ad129e295c0bb844d8b1a46aa1d6c24b090e16fc1d6844d10e61c4497b45bf8e3e0c442df8177128111361d693b727ee1c6c243844d274e2562431c3db135e26dc4ca8997134a26a44cf86050e8e0c44226484593d6070e00d8a25006728b44a48a1d141a00cc49f81c28d4701c403781d3074a09b41ed80190ef2545419084070daa58da0e9c26d03a61a8c36a95148d47074c13684070d45208638389170d251a8e00c807107b60864136876d0eb21ed403987c50fd2196c340879f2e2a17b6190838a83a70f442f683ef023e252400a801702f201bc036801b03a61d644e0862113ee27d40e0894522fd1886037806d0036074c3da8a1d144a070418883fb007e01040bb9169075e430419a887322da4da41b7853f0b7117b603883db00da09b43b6803d00821f143f4830b0cee1a1c9b6444d8eca4fe2136c1031495077eca2888b0945006e081826d0eb25dc431085ed0d5665840ef801b14d62b543b983178bde4b743cf88c70c6a0c5a00dc26d0bda1aaccb085352ee21ed41ed801500361b3c2e985f1093a1c1c473811f12e9077e13685ed0d5665843ac810307b626845528a890eda1b3c2e885d3089a17c43808a8514de2a4c4aa86350ed61b2c0ef45ed8c4209b4bb88759020601b400d807100e617b45528a5515321db42e9844d14de14dc549844f0cb6141431b8c5724f610ec54245ed8c4209b4bb8810307b601b403886a3137a29ac585882113260c1c17385ec9043040c3518ad504da2b44b2b89e514051a8e310826d2ee21d641ed807100e61db42e9844d0cb61e7c2c288210d46267c9de89a8904329449de8a768d4701c4039826d0eb21db4226865b00da5dc42e985370c42010c36586a314b22b34564842b104111362e98017003601cc36a93b50ba21534226883fa5ea0dd431946a38a8609b43b686212ee21d6403880730cb61e7c62b8585277a299452b88b514c11886136977102060f6c037806d00e201cc57d89af1522297c56285d314f2188457785052d36258a310c10300e201bc036807315f609b42e98a7915222b141ed89af0eb21aac2e898430be22abc4b1965506a610ec5754339800a5872136ca2d07b601b401f807100e609b44db83390cc218844cf85c1325e1a8c4d08995060e25cc0918b3521f118861ed8339136626a44d0863f0d2e00fc021980532b610ac0c5911486730f6c08189bd13521d1c19c899f2c5e2682136c10304da2c4456786210672299c54d87138ea658ba310c26d007e010c54d862115a2277409186a332ce299a351c6b307b601b401e804100e217044318aa08c4309b46c08a9b00e201cc33083db00da01040218307131e0b9c2f68a670b82491491c860f23fd17b601e804312f909b641f8103149609b4c9785ed0856281a2f6c26d2f4601c431080730cc264bc03780430ba216c43518e1b0bda2aa2351c07300de16c403683db00e20c1c35185891566295c4c186970c7e2912351c07100e61984021927524e61c4c4224621af4600141ed806f002e005402180730dc61744b289843143a286447385b113d60604310858902e24672136c74704da10ac351962f11411a8e2e886a2908b18fc31c8afe8d4701c40398661085601bc01f80430b6223d431f88450d462aca47ac42b11e917b62c4927484db01bc0388073121219842e885b104da39644e289cd0b824a32136c07100e62424330803f04da2acc52b863f09a3048c2e0912884db01cc03785b100e22424330803d0036010c2a0858904da1ac4a3585c1300e1344391844d0d0a519450685ed146509b601f8a6504da18fc89249098672281a450ca8900de00fc02180730ba2273c2d88aa902461a8e2c491108ceb1ec433a46218b8201c403986a30e26197431087db8d561b3c3814713803601cc2e986d50eea17442f8844d28ca1aac38346a3820629ac2158aa48c432a642158a648673170419c4485807e0104173848515b627440f990e902462a32242c03f0082121457a89dd03e643a40918a9a890b00f40219771090a18840f989c912fa2712310c03f007a274c5488a5f0246028c7e44485807e00f4020900521d2028c136c97b14a9040e1ed806d008201c453f8103090a0c2c1368a390c420ffc4f589bb26b225dc17386a28c4329fc081826d147218844bb82e713761a8e51683db00da01c418580410e262702315c50d23f9188653f8103090a28e41ed806d00e20c2c0208ad1307a4d644e083d113d624249d9893b31d909b651f876104da24dc47783db00da01c4081830b090a29fc3648041147228b434b863f0dde0b9c4bb8ad1307a4d644e089eb07a2211a136c9db14fd082600292c4820726fc521862b041201bc01f803d008201c408183d104d209b43a185351f8e27041d28333200d040e1048a2d0d461aac3da862b05c229fc12382610d920f6c01e80150032010474288a113821d0c1f4825f13d60ffc3ed95a3122212044dd83190d2628fc08186cd071a188451948a1945a2644104462b841218ac1e888a10e8614d449e826107b601bc01f804100e2239c51683a503e647ec19990e8931b00fc0208331066643ca4c2c03f0082482419b9100927b18ac1e88984914318ac1e889bf11421d0c4ef48a1937e18ac104832b15ad) (ReplayFast.packedGroup 6 0x264e1ee994093231d3c70149418da225024c7c737017126363dc94a683b3100c0ec49898d4e510a083c6c7020d261e3a99988930b1b0ccbd49838d42656a3f7c6a130d50cee3ab833a893711643f7406d893601b24bec4051c3910762a4841c92f70014a584977800a528a1adc00506b50d86002836086bb00141ae43438e4a1c9c3948723068525ce0af81610f4d259e3a997c492c70014a25495d8f6660c24acc3192d8d255600296cc929f025c0bd49498d5a64e24a2c3d92d3d25062499898927f1ab4c12492d8e9e24b212ac2552fc924f6002949c86770c4419d49178eae551a485c7b113dd1b963d886e492131d1cb094905845620ca20ac4152e0923d6146978691cf0f941f18bd6916b35a40bf8d38914353a4aa483e92e3e509a445c6b1261121f63ab955a839b07342ed44af82da12ba0e6c1cd129911be8d490ad035a458a0e6c1cd08dd218e8b290b1034e47da427d165035a42c241ac1a320b11f860d0916488df20d42ee8a4f009a014c5618a5d109e2b8c36884fd10c62b7c243896108de26b420187e112664d8c0b785ba88df218c56f87670d82181c34884870f5e11bc8ed83fb05f24cfc4c489370d5223c4124840513f1213e561804d00a61aec42786df2f1611bc1fd886315be1d9ca178a8e90c71dec421484f958601444d6884f26f62b7a427c76730a22a3a422c26f1e32584241ac5dd00a6013424984fd0dae5e2c527894d108a07360338065009a013c0e69021106921164b08ac3135a2b7c54784030a861f844999363126120d60e09024904319dc33e84fc8f0b1c8c39485828e8705440a7878a8d474b74b1693708ca365647f1851d0d5a124c368860b0c120aa4b9f841f09fa62ccb2d947c869b1ab4154841f2cb6194455e807d08fe0d32328c0150e5e1c9c120908915063dbc2d296828c9b65647f182410a3a1ab43688493306e1324078841f05524de49c583028c631ee4249851d0d5a1b44304844b2716136c27e437786ee1d02315c1612d9e18ac3b885ac8c570584ae4462189f613d4349461b87ea0fe41df835f800a0d7a2d5c5ab0fb235a42c38ba48b572e4c5c7858d173114de0ac81152b69136e99484fb2ee910f600a972e817f406481d87852069002e408887d017e002c21e427d894a09f21cec39d2b350f6ec8185da860f01e403b865e8563186c32684d8855f0054398879f2ede090ca4642ad870253b41c242738ec21d9c72242718e8a1d3c6fd426d8e8a1d449bb40b982c202e20e1c39b000a0c84a13835f07ce4c420c1c6990e1504d60028b3682070ad415992248197424484382b1213d027e04f82ef04e903168838191203d01ce06b80dd1f7d01c60a3813480db0964062809a8087005404088c904821e82020c01501f24b6446487a0807f0e144828386807b0054027931e80371d3ca1697de80331374a01981c802f1ab436685270ca21c0200ac0150e860f4400b89eb07b62664125801b145a1d3434f87bf12424e1c9668a1d04e2252200bc1031496287400d8015137628fc3a283db1332001401f8041258a0f9c4bb82470d4e005c1e887ad007a010c3df8929109260b45038a2d0c0a3144c42890b1471005e20380150ef2001401f8041258a0f9c1ed899912ee0b9c45e8a38802b005c5218015140e00644bb83db13322704183884f145900661ed806d00e2060c18580171576070a00ac273141a29fc183801b0d3627043d687510f7a141434d86cb090601b4039818304e6127c29b826d002a0f6c06589c1003201c44948921112e23bc37886ed0c6a0abc26d8e950872641cc5382ad04324212157c5050d3600fc02082b5055e0accc838f411f023ad4794836b066a3d82242c69109990eb63a894c484e709cc1364307830628e2139c1831472006c13989c107b6266434c83fb2756101c4f542738db65e7a0e9c1ab036644ea0e1c3f33079060e4e081031496006c51681832c9227aa0c1c69f07b626649d583db13320ff44a4406f8ef2101c2d5401b9486005e00d80170e85006e4e0801700de0104038832b0036070c0c1920d066a0e94925418380360cac03780710305070e00d832b002e01bc01f8071220e060e1d2818280370cac0e1806d00e6006c00b85350eb21f3c358853d07b601c43598307008226645168a3912ee281c0f982e70c55070e03680170a6a0f6c03887590f9e1acc1838781003626ac5708485130d060e4c68984806748d480b82732405005e01983db0032005400b83e907da097c473800504da1ed4036807100e626ec30b86610d561b3c41098428067005c4dd826d002e0f6c1f688e70fb600cc51f8999145a142c51c897705ce4922019d3b50c620dac41a40178d4627ac01987c90f9609b43bc86a307a2005c00a818307de047c0e187e9129218844e041c387b601b401e804100e21a1c3678aa08067006403883db0066086435181d307a227ac0e183ac8b3f1f3435983ee838709b42ea83db038626621d6c26d0ef201c403783a5002e0eb43e6872b027a0e1a1d6c26d0ef2005c00a86770d621fa443183fb03060eb2019c26d0d46006c1ed89eb0b3e175442289ab07b600cc4cc459f8d46074c1e8801b13d609b49da83fb002e00540c185d90b3e0eb4431459f84da00f402180730d6262cc249946709ce13321d6c06f003601cc2d983ad15ca2b6c4e88ac112ba))) (q (ReplayFast.packedGroup 6 0x547c00b8d790ed24c8c6a6425b92724df4c76951f002e35e4a998d810ede1adc42186c70d9219b43b487190e1a18244398c7118b226d44d88c470f6a1d642258667166231a448e840b04b658e460a854b10f627bc3588c38802f198c318801712720d32331c01712724df46be434d8fba1f7c3b4834c8c63005c49c9533125618c200bc017127254cc9be86651af619943ef86c90fba1da446a8c2f1a9e4c8c69744e182e21d7200bc4e10cc620b43e587a9002e1dbc36689b8802f005c49c937d1a7926e63ac864f1126595442193eb0f3e11ec0b380408f5324e400b87a8905b198c2708017127214d43d447bd82e220ea3d4d37d31da35e446a87dd0fbe36f43b48c15264637c23aec93910e60ebc38f875c8cc720b400b89392a664df46f98e0d11aa1f7c6df86c92646314a318c7dd0ed218c2270c9392a5624e4a9984e1125618c69be88d50fba1f7c38686630d921ef43d444e1927263b449584e1105a23543ee87df0e1a198c36487bd0c620d346f293231c5520b649c952a8c6331c462591b318b9138649c87df127224ac33184e12a3a1f72270c93926fa383c00bc5e3002e171a1a6c6c90c9e5dcc8d98e773141005e2a189390fba1c343ef866b0b6e231445498770d921da43af88d509c2005c1a698ed2a6614d4318953326fa297c0bb8bc68c6318c40b88a6a8f53299472e44e192721f7449c876931da4df46bc88d50fbe1b246968d4d264630b212ad51b198d005e00b892b07a2396c1a6816b127263b4a99937d10e6502c3ee87df0ebe1da412a87a9198a138473b8a608f5354cc2f1953b0b8a1ab441687a90f922242416c5c5144e1ab43dc86c90d6e18242e3930926f21f241de963113ba316a12ac6c90d6e1354c76953326fa178c6bc86091086102c3dc85c504aa171c24987cb04b61a4a205c9b9182d005e49583d11cb624e4c768873002e102ca0594f288174df4c768d7904aa29ba00bc92b07a2396c1a6816b127254cc9be8873281623543ef86c9081620b400b953b1889005e2f185c52a66095400b8c48905b331466c8e771059102e2f185c6869b178c2e38939081624ac1e88e5b14ba299c1a685e30b8a1ee43e487cb1392291498483b90782466a522c939081624ac1e88e5b14ba299c1a698ed148a29be46a94cb0fbd29162058a5d14ce178c2e2893912560f4472d834d0f921f2c4e49533002e235469749c9927263b49be8d7911aa34ac448c3eb0f721b44249851d32b23f8c120830300f203acb2d8a4509fa5a34bbd83bd26010d362f185c50f7263b49be825704aa35e43698891144e5dec249851d32b23f8c1a68650912309549be88d51a5509565378e7714de63b42f186d90ede210c30482570f7223543ee87690b8e1f243e583eb07d21a4c2e2849713921254984874104aa22442a58dca94df63b4a998d812a66178c36c860904ae0aac3dc88d50fba1d7c3b4884314ca1f241f583e914aa171424b89c9092a5dec3a082550062152c6e64a67927254cc9be8cc531da23543ee87df0ed213844dc8e7714cd29869918cf089c31b244168c13183246cc60b4017802e1382205ca5d127254cc530840b114a150ca9998ed11aa1f743ef870d0ebe1da433186c930ee61ec3188a6b19e6306c9918cda94d729ac60c8535182d29ae4dc853514cf33c49918cd89373335c9918cee8c631adc364866d0bc6171c9528631188e14d462446318f72210c30489b90d624c2412d85350a3a316c318870684b7096c12e87b91b0231643ac89df256926e64dc89b5187221ec05b8b2e937314d44dc8c3b10f631aa532ce2f18ea4c8c6f44a6192724df452e85e314c21f7c35d8d790a6a171a530c93929ea297e9be8cc5254a31b252ec93910e653ec49c87de8ebb16041d887190eb9217e452885f0eae048c19d961f0aa92966c34981c94af35a40bf8b9289c31aac3da87590a6a13843324a558f6a1b34355869294a315348a64a4ba5825cb2270c4e12c61234e2f388d30dd92916249965b01d64c6427e4a4185ce6002519c7b1329d28ae05880b3004a542a3f7c7ef146628aa51ec76d0f45289601c80371449286e31a89848fdf290451e8a112ee2281450d803500721fbc5154a438d5254da46bc8d7101928feae6835e94730434bfb4a33807200ec7924a2d87ba12ba1d9c71f07652896454886130ee1c7c19e4a1da11209044e64235996e0f5c63f4015802a08d250cc015278d283600a8c00940f00545414a03802a2a8a500c01529b127ee00a963293f30054ad44315802a0c524fbc015313527d600a8a00863b005418e48c9802a23224f7c0152aa927ae00a94d493cb0054a9749df802a4cb24eec01526d5276e00a914293b30054974441b802a106a4e9c0152219274600a907c939f005487649cd802a3dba47ec01511f9272600a93b8938f00549c049c5802a4d824e0c01526a100c600a80308103005404049bf8f7205f24ddd46f137526f680a923f094a48e24ddd4af284d10be22c842e854b0a94129825102f126de80f826b241926ce1dd83f2935f026424e49ad8f6e638a4d5c6dd0daa08622b3c90f0acd26a6b7487ce934b4fd40d981ab229510fe1f1843e934305c49724959800a2562008c229002112863aa84a0933f156c6c8461f87fa187a246c3fd091926663a98cf8932f19a4c4a48fb8ed223ea4cac74f2811) (q (ReplayFast.packedGroup 6 0x37ce59582e716392f06284850d1a192ef66f98bc10c762ef26fdc49309f9364616e936e962f3644113822f242d2c4658b8b109be718fca274df18ef20ab24e0c11b138137a6277853a9bcb18fcb4b4dcda3861bac8fa4d99a0c6069c89a4c7181c231c2588cd99162241740d9912e9b97312c6384c75829231d2625c0e5189536fe30687409b7b089c11792009b234814114924e9a57471484981a7229d335e8e281a1229d26964d290a123ba069c8ae4c5199ae31421c8c22f07212206562888098db31b46b44cf98d021fa267bc14b0292050489e4cf181a22bbc026808099af335c0d181a12079335e85b81ad20812c5e5888b17035606a48254cab8fd2176a22fccab2516117c93e4cab88d2116c9414c6998d2036c071901298d33fd406f91be81a731a483680d31fe92bbe5778cd719553366286850916dd335e06f80d91f6d32ae7fd80d320e92bbe06d80e301aa3ef2575caef15d532868bf907b035a452a48dc773123531d60a781432171039e02680e7010131c6ac39581211931b631d8e4e98d708e411f835e98d3036c06a8fba98bb2da431f8b6298b711fc2d94889911214f262cc88d0e9a562a62bc63117c1314e1738c2e9837052460d4c51a07e43040d390b4812b096404a82da989b14146934c4b81ae41d2624c4bb2f4d311e11293d0988b011482b4c3b81ae03747db413781fe04da61cd167034e42ca60dc14d0282451a60cc14302a242ea60bcbeb05ce309a1c8c46b07213056079853c98271ab4a2447f3808e00dc3f988190b5a156c4834877807621da558c55f156130063db85da902719e434484cc8937135cb81881309352f1e5e3922d044a48125e3c227045647fa111cbc7044608b410f922084472f1c90d8223245d2f1e110822f0456487a4fbc32113ed102e2a1840a921b221c0ca890c97431dec2c14b4b814654da582c48716092cd6837916f035a44fa597c18d031e3f12443cfb3110d2c5e8999171034e4182588cb11036206940d7904c962336640d181a120a5001e159800686ef15ac1bb4b0f830e06147ec4b0b966e07046444b09a5ce4e4a57fc1472afd2bee0e785f3039e1db43ac87cd0fa219dc35997b50bee1e8c1cd8afa95f34a2457c903895f7101c1f74af9894a49da57ad09309ae48f2577d04909ae446a4dbc2270456480a019c033201626da134d241242a4934134925c95d7440482490d3259242fa388c58d0f56655a353c6a7048e1eb424586cb15d623c4463892927b61c44a684aeb8e361c3c9ff4ae589021362571c545287e655a570c7572a6926e63b789b895b70fac9a64ad79cb624849c397be95ab5394997942a95a31b648214acf8216554a566c1470abe1672506c04d14192b26082846728e61f643364ac5829a05440a990d68d071a0c34684fc95831a2434084fc9577014c2399452858f0784163805108f24c4414789c52e252ae6aff9646956705942d64aaf8a0a4ada42fc77310bd1c86b0c92ad0e4129e6ab18a78955743148b881911fc92aa609181f321e12a968ec910b030a4662098c131204a06840d39066954705c42c04aa18cf21f3254dcf9716a92a662f291a69527062c0c390da9523439c86981871fb12a3e54696db16952a360b6816f19ed2a2624986d709f925760278051070117a646785e88dcf028c34e8249090e61740b888c71196223c42493b3095660b4373895c950b014411b808095070704a73816f30b2232a4e1c3110a8605c44e1885e87670ecc49993a2920b053c4824a7faac6588a270c17107aa5f4c2704a79b0de59cc9f6876f32e929de95998ec94df1d643e88a6ba8021712533c0b7176111163b8844b088a4eb2421c7530eae32b23c7c78f1ff2472c0cb90da8f1f1e3c0c9884294cb10ac46388c5111e22a4a9b8197130d29862af866c94bf462c8d386eb236127261ec89c894bb05c426f4a4582e2102a4e4c2490d5219d24dac16f104526c616984e50d25128609184a087674aac9b181712f4a16e433983b2908f0f5442349838eae4c123c7c78f22052476200817728b9246e002839b0f412386282969a91bb1d64a0048d3816a001403d823b2e320d72455c31907360d7a453c6372a0121ee243850d0bd51e263a3887f11ba184c3c481eb071a0d6a2f5c16f038217ac2dd4843a1b606547e6482d87be048c40ec0a31045201e3d893348f531b6412b8405042e54ec4be97d901220b7a3c5c07d29691e1e11e824306bd030e06182f731990cc66508cab0eae3822134c26906622f5a0fec34703f91d7607a828b2c691d0e35586cf0e010a1e0798287011a5d52364c0e92dd919b60a3859d27d201c2331cc250c7e1a5c3a38c210d92309c3ec9573186619b43318c1e8cdb175433692f118451b263648c1d184264bc6058743065a30ca3a1c6c9183a64bc605934d184218fc30287b102461d0c1f58c0f0622201c2e88c228e87174c60f8c0b17aa5404c5d88d88d9330a4610863f300a4dc44c188e11156062c4c3466d8a86244c48d9363114e1fe4a72987f0bd1199e071878b0f0e1d0ca5046638d7a142446946319a360b9c60e440ba8f6005a1a6d8db002d0bce00b87dd0fbe4da4a91420ba9c24b7c0c9950e817b0c641ad4009845a0bca003c21f103a203c05e80070012082a12dc23906b5005e49c87dd12721f7c2f187d70bba096c49c937d31da) (ReplayFast.packedGroup 6 0xb5ca9e4285822611ec2d681610dc64b4c67a84ef2e12032455992fd1876221c48787b706121db453d847b0b5a058474586e325a633d4c808167027e124c36d8ab32bba3b4c3cb8285088620d43b684930db61edc25e85c70d260fb41f4825f0052009452844439d2624346f997a30b8d0a161e884930db613543b687810f6e276c35887cd0d2612e41dc8dbf07de0a147c98c511b3231146508443161626dc992833508b2484a7d5cb3716b62d7c4e18b429f273e4c7408b0b16b6270c5af4f939fb641acabf917e9da71e849f5800513b53b0e0c281932329399635a82890d25132e249978a8227243c08942d78f6e36d418688ed0bb1044e969910906121db4aee87b70dc60c2c16b81132e7602e40814113abba1b8c969830b05ae0c2406487b70996044c46e87590d621f342ec84b70db60234ac886928227132cb6286e325a65774185910906121db406485d932023adc2e386db092613f408995ab1cca37cc92344cbabba1b8c969830b05ae0c243b680c90f6e132c35893eb0bb21b6c24992a7099a56ac27e44cbabba1b8c969830b01924b4c2ec8eb70b8e1b6c249847f09963b4cc5b4eb78b8e3d02081cee714be040c0c28eb69d171c9c39e873b13b1276e4ed83f89bd33a2c761497992f23a3a61dcde91523038461d48c195223e4c4604089809a57f404489c09f37062c0c6901e9f272a440c28f8b83223fc26e5c677322931c66388dca9f074904913924d22c242ac7c0c0d71dbd3d8e3ac9512989b313468a45b386de1e82064c0c90bde17d42e98f630b661edc3718e792e4e3e0403f8e9b015e00a401297292fda20d47c186810daa1f8c05c8e97177a393a7c1c0b30f6e1b8ca818f41314e0a545de8fab301d3e067b180c90bde16a43b687b71d2a4c547d697189ee3464c8e78185220903262e280c89edf1f9c34941138f6e3d0416b81130fc103262ec85b306121db437192d301923d8c3db8e792e4e39c405c8e948fa31d643e84f638bee52e2427c84f235d3ca616493289cf747dc9328189235d39e673d8e79239d3c7e07880428b673c7c79481610b660c242d885d30bee17bca34847f2e4a3cc40948025274220d45de91f51ec646b27b4cf5b22fe452c0d791dc9ec7061c81b45b39e52058478f97390dc63c7c2d98f630bde3d027b3d01720761bac8184f639e3e0c226f8c90f1be13d864978de51ccd3d6e7ad919b035244e27adc1a528c53ca67948f1f1eb317bc184483fa76a1dd441f4f579eae43ea794cf1f1e520c222d9c47b0bea1e2c2d94f57a25a1bac8904f4d834642827a4c0af053a023279bcb5b16d6262c5af4f1f9e3e1db479b81610bde38c42d694450b993cde78f876d0f6e3cda7a1c00506921e827a0d2891e73491c37592929e6f3eb405c4d99a05236640d181a120a93cc6148980a9e3b328478e9069034e44e278fcf1f1e5717bc794c5f71d293c7e2e28f1e9e4b553cb62829d049a188278fd4b91d29032623d853c812b033404a80c885af1b8c3048d952861025636e82d701293c760d181a120b53c6607580428fc31f848fb4a75873629d278ac30526e60fd275bd0fb0dd644b266bccd723151f863f091ae8843108475b4f09a3de44840c291a69d273bc48e248359d2604c441a9024921b24348fb4e95a25647dc0c291ae8207297c77381852241032e08180cb1d2a48da77cd88f07e93bc687d818523153bbe88e902f03164692773d2f9238939d68118ee1204606a473a4ee1a29206cc83c4edf828a001a12fc25f06465762242c67f090929d6455831914e93b5ead98eb29da7134c767c02908653af624b809a9cf739ec80e8187232539ee0c48e7a9d6b3ad48e14e679cce43440c88fee9d7306140c88fe89c5738ac8224eb5a02a064487c4eb38cf21a242644e459c8a4742754c19323253a961dd83f49d2b0ae490e4e0986320d72385c7450e15270639e873b13810d660c6917a83ef0d741ac873d03ed2e1666c8e090a0a2e12622c047188901fe03f8e949d43012c02391449d3701e403a85b09d2f11fc32f8e9580f616c2749c131226d3736bca953d0b6126ae0f089aa92eb0a4c4ba4b2f9b9a47b2486d0dd219e061c7ea4887921a221c5978fe121813a465a183dd16d53a065a181c11981399e0c281871fad398e19a8b0a9c973b5c7258e6893b70fcc4ed93429c97392c73181851ccd39ee0ca8fec9cf33ffc0c7917a9ceb3f740c890bc9ce75b5478841038206032a738cf89158139b65b2863716c539ae1ea83e31995399605480ab2eb10e56117814f0729398633c868b054d3776ade83bb2cd9369e14182950d2536366c68ddd1b1a14146d34e5d827a1de4aff4e59aeb202ba727d1f524c6064c8944e45a3761bac8e64dab8cee63ea67bcdab19ee438a6d5d829032a064c7ea4cf7b0423ffa31dc63f0c7636aa63acc7519ed114e8729001031645f214cc47108a50a1614282989c5f062c7fd4e2b83223efa07dc0fb2e35387618c835e9c371a5c3a3960f2c7530a63318c2898a7314c5f84e0d938e13f214dc4072a8907de14d81f69c07307c1738be28acb1a64b1f87510ac936fe01b803b006a3f3a0f2c20103ca36fa6c8c3670e821a2c6c84c6998d2380a622c04b188937a60688de901a533de67b90b7028a435a704ccd916ed37966f296a91ae531a60708c689c0731a407280dd1ff5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e7463a82370a7a31c422c8f830ada2bac7788185227241a400391868a7b3cac2e344e9822e1dc420e8dbd118110767e285c686eb0dd49bd40918302022c04840fb82ee2a42048c181012203ea0c0c9bf2fc101b608b81810dc611ec49785b502b6352ca8297472d9e5154625806d295e2694587406d8dc6060423d811728aa24bcba396cf2e2e352c2da806702b6312c29e84b9083a54142ea85c70f6a1f245878b110ad215bc274806c961f2ef458791f88303045c67a95cb0ade24bcb8b81811f8e171a0c0cee70b8e1f240c08f5699eb045c7b3856f0ad224bcb8b910919ea171c3e48724925f073c4974e7f920e002c40f4223845208bc111836323f52c3e81d8191225924be4978dbd022d24be08b87711bd6168c58786e31dce515449744bd897a26c2587c1170ee237ac37185a3020651545874deb9e86558a6dec7710ad2171c3ac872499eb3b9c0c38a5e822f3eb408b4c59ab9a62f2625c4ef19e92066088955289833d642694137903204da08bc11709821b8c7dd44c1822e11ecb6784c09873566485944c1822e11ec0e786e32e2e352c29e8493317a3ebc2608fce983349a48b281b321610dde3bb87b706ed30563a29348846708cc9ab4b17830a3aa2440c14911012c3634f8c58959b117456649b98d5626e2520c69d148128963ab8a2485a3024c1684abf828257ea09bc141026d0a6e3bc829a94ab08ac6de4a3981c2312a4fdc149183126ae3048a5483fb08ec0fe498f8e62263a118c2311355107624c841c808311ec0204101806e04023f9c1612e1d0ac636182b080130394004477b8ea22afa259c77b13f5110e7f8826b2305083685891f7034646ba0e9d08b03a6413c0d4906c822f045c3ce8f411f5e3eb410681170dc6168c3f995df182a12cc2768b0d2b7e39941de84428fe73eb408b879b0ee23cbc1a48faf147108363b881170f362a843da85690e820d04b1e859e822f3eb43b881171f5e02e2098c1871cfd045e2b48c39283608343b881310116045cbd689bf1f6636bc75b835f23ee58046f58b0a826315c42b68c39041a16942d187f3026217547db4131a83647dc7e58faf18ea1774944912b24a2491c94091651f5a3c9409847f3841a30e42b685710b4a168c76b941b0fe5280e7ad8ea08fe731d47d7912b24a24a24923928122ca47dc7e595fd026308ac22d81310fe5276608f97d08e4b3e4c0be462382fa3a52274c9d9076e2c42036c40d00da280a217c76726bd083610685a50b461b8c31187250e4e00143cb83f91e5e59bc60a84b32bbe57f414b8e6509aa43bc2748b17085d188e3b885a50b461b8c3d08f2f01e659bc60a84b32bbe1304542841d09aa3eb493b9229248e3ebc01d821f2bfa3dc4311842e9e5f16949fe98bc841b168c37187b5154222cccb08759314a305429e85330cfa19fc20e806501da4794190859f02fa026c18e41d9841a07641fe8ccc9cc73d947888ebb1cc63cba7e7c4ed1ee302347b8442f809644ac928924721624a0421792768097012c02290a6885f052c06b842e9f970384071923e9f930fb47bd4fc782c2558c1f6939095431c9c5504fc58f6a02e27dec7c30e9e63da317d1192346062c81642dd85ba18bc1564fbbaf363d02525d039225642c48b28a4b120d3ede5e092889f671ed49f599610cf2580267ac0ed19e93e4e3dc94da9f17471483d80d708b13a8663a90e7239247bc75091e9006e08ac072845b26493d5e52f81851ead06063da95bd01165d7c1f581809eef11fc3c885b09ee339949764f5988ee07dcc5249019202184a168c2d1261936be14b92f300ee07fa31dc63b1b5d3caead396c52e4e3dec249973086b33dc41ac90e30312433a1accf7103260d6278ac14f02864542769cf7703123bda626c493104213225e0cbc118993ae6bc38cf69d2f47b488e8191205d3a2e8228fbf0316419a0f3c02703ce3b6a6d9d1f72072061c8d74daf9b6636ba717c47f2655373639583869aeb0fd41f9829706bd26c64d892a6818b03148e94b0f961e3e2c869459f8b3e0fca548c5430b01034e54880d2994306540c98fd8988b46bc895818b207130ee61d90cb1d7245da61dcc3b1d72061c7e84c3b9c5e437a61cc1cf31790b5e3db87e70811032616b971f019129461ec83dd17e5276e84b81a722a9108e21191d288131d041e1983285af102437182d700fe540a204c2d71eb2276c2fa80c914a20b5c371817d1e82658c2048dcc9503243c10c4a7b987247e2528c9db0bde17dcc5e49db86120b5e064817d0192276c04582d70bde17d43b687b714f61e6c5288ed72fc1294653d879d14a129ee064970b0eda0a6a528c0c905ae17d42f789db2b5e03c47a049db85ae17dc2f785a9150127060b385ac936f064480b4459a38a41ec8a580072371110e1a083f085af044c064840702f9044e3b699008193032408985f50bde0b5c22187e50f6e3b5c05c444382260b5c0b085ef0bea17dc2e980c908861164ad397ab09a51166b928b110dc64ed474b8bbd2525110e3db876d2f6a1a0405c42d79e56044a142c2911e2907de26986b1099e1254219411381921b8c969811308f633d42d68ab30db6124c0b3816103ee0a12143c0a9138239920fbc4c1097e1edc3718fad2bb6523c92891f722560a1c14481f71aea2c2a142c11308f616b40b383090dc64b4caee80c9050a) (ReplayFast.packedGroup 6 0x27548d98fe31afa10bc68f4a4f89464da449c80170806280e61887a9274635f248fcb6b14061f047f189d48b2335141e88a4b0b22358248ac9f10d3e39422c8cd8b122a27c434f8d76869b1bc42c8834d1496293c6708b91123e37f2527cb5b197624746a1434d8de216441a68a4b8cca17147f185dc936f32dc9de8cc2869b0d346aa898b87a224d66b58ad716c10d361e8834d16be32fc49a8d5e869b0f444db89d51fc6280c56b898b069a347a501cf3716ad27566988ad716b126de25193691256005c72d898b96d622b62008cca8b23351437885a50f861aac2c88a4f115a34ca497c6d308191646355889307a22db46668d6d149e35846bf987111964ecca878c330da613c42c88d768f871bc42c287c2922b362c6b08d3313163f8c69046c19a6e1f046a144f18d5613c2217c6c1085d22b636888ad0e0512c62588706919f4d049d148ad9f72281a41fd5f90e0d20861d080808b233514690842b0d42181c3d986c30a0607a496885910c6a092c4ea8c328b2334843d98d4517ea09242c88d768f8733341e88d8b1aee22344909387124e22a46a28d8b0e9e171c6b08543115a65442a98d211a66107c60947c1a6ca4af43e04237800e08dc6c246f18de21f0c00383d110420fa4418cd3f1ab6359c5b385b3191d208600382379a7e331c6ad8d6716ce100411b47f9906e233a3e1c0070b8e073c6b3863d23ed1bc60038d848d1b331c1ff8c2c8d07262c5b78b790cb71a7c4f8463396fe077c5e145b382462a0a2b9c6ad09e3651c383852d140d13a69fd8e5a86ab1a7c1aa44dbaab240e222ccb7b0a062e22185d8a319a10b2e6828cfe81f35e0c50340159a122f341fe8c72800f1b8c00380f90c12372400a8e2f0552107c371990b1c465afa00ac01501f20aa420f80071b921b8c1658db511b6204a165c6090dc63e7c165857332150b2e7cf82a9083e1cbc30487270dc6168c2d2828527ce39c47118d8c80830d7c1fc4015800e03e46e488cd0552107c3718fb11c465afc46686090e4e0054020805304673b4457640f98596175411980070dc6596418580f909d20a441f69563317903e6165830b000e08cc07c85a30ee216943ac856d050a1d6441087cc86170b2c11987b5000e1b8c18584e909b623b42e2430b84661f240039659059603e437183d10b461dc42d282850ae215b46de85c509962a2418283ed07d61034588809085970b2c2b782330f6a001c37180b92cb20c2c798845909d20fac260c17d12191166003830b1e6208cc2b796590f6a02e416585690eb21c94486430b8dc6001c11985dd05961ed407c86b108b2141c26042cb84661ed42b787c9017217742b48725000e3cd42b686e3059613a414884f1314e3d82165c6e3000e08cc2b785dd0b8a1ed43e491e50ad21c9479a856d0ae20f442d185a5050a0b2c1f683eb061616cc32d430b850a0904487975b0dc60f4418580650c66196e5888faa8c671f9c4ba849513f10b2e18293730dba0fbc3f4834105964f9c9f5453d849619d2278c47f2f310b0693c82c089b754f4bca85b48937126c2674285809a3c62119c285000e08cc2b484fb09ea14f42e384f084670a1426d80072cb203e42ad85690ae215bc2b6853d134a1a0c2e38291017208ca26dc0070dc618cc16488312df6136a319c285000e596426a80f90ab615a42b8856f0ada14f434194af0b8e0a4405c8f1d1495166e8589165235e56648fb457398da143431d453d800e1b8c1fc83f509d21dc44bb44598dba4b1cae942858b8e001cb2c80f90dc615c42b785dd050a1edc05c853d0fd21b74ae9932908b114f62e394af121913a632c9717274a16d224dc49530c10b2e16582c30c6508365de820c88b317343db80b91cea2e1474b4233a1624a0494484d71495045e34c938881f31b8c003847b0ae6579424980f9022e1ed427689752fba01a423d849b008216d208bc6592e6254f207cc5710dc6001c23d857309fe0f4407c85d52c1a312c4d282e10b0a11645b540418ee2169402040f9a1d61b8c003847b0ae603e4119937b09fe0b842c284e9022d08368b391f9187246c208bc5d507f60f442e394af041a045a278cfaf12e913a6164883109e25becbba4117822e13a45e98a77177113a634c93471b6d126e3ac85b488b31a643e18929125623bc3fc86f10bce1aec5dd41178d761ae45e44007800e1cbc08b86e308b250c423d9455093643ac583401588f61cbc39385a5002a1e8224dcdeb2d9d116600386e308fe38b440186092b9e2a142cd4007839e001a20ed10f204e062c8cd440b881610740d781b120b5107683481b32271102e850915d035a466a1bac7c90b8d0b3e33d868d099901b62258a88800f001c371979b00d908de0b8840a830326dc87d40e7a3c2126c8f4409196862cdc5b68b651e4e2caa003c0070b8a045a003c1171b7a045c00386e300da1dc420e847f28aa2302003c06d0f2e16943b8847f000e02442b8806d0dc611fc003865b022e1dc43cb841d0f3a1e040738cd70ad215b450185c70f6a47941ba85dd0daa20fa073c06d0dc611fc003865b022e1dc420e85a5030212dc07382370f6a15b454485dd276a245436a8e93050e57dc6cd82cf1be508de2e381168303045c3b8841d1181001e2b8806d022e1dc43cb84e9030214f478e80068303022c0c04007822e13a43b8806d083a)) (q (ReplayFast.packedGroup 6 0x6c48bd495384b23af24a1c7731b9a1e8a48ac401196d239e3cc87930e81233e33f86870e09224e8bf907b036247720d1c1a30342414243ac875232e068c84e4875834a06ac832486b8c7e258a185c30b1dc262d241fd6250f4d20c6017803e904301eca9347db828e1f6a3e1c0f30f865d5a3edc1532279038607091c120ee471c8a38edf236d1f0ea4795be8f57157c73f4751a3ee065481c474da3ee064c89546f18e465d92360c0f32b5d1a9e03c99488d1b1dcc1564683842e0e0200ac68d002918ce00295ba81c318cc07080d5211d18ce8e080d720ed0e460a983908c5b1d3c3a687511939186693f90a48b872fb42158be08b4b1aec26f458faaee34d42c78d4e8b4755a41ec8bd68b231dcc8a643a3874620822c0c8e717e60f7c649457394a22f741f28cca8a5b281c3cf45278a5a149c0404031849e00c22b4c10b2cd90a0e28e977b306e1a1c14197cc89e335ac1f28bea81f3194c07c44e99ad633041eb8c8889831abc9c1442f8cfa1a1438342fd8da2147417e8fe2859f0b3cafc983288133ca4a02870687e3331c0b88d5a877b38ac83c4377ab7e1c1a0e6c0ab0a5a07321a6c6810cf22af438043418d9e5f32187c1b1036644da185c30b0352069c84f430ba2b606ac82c42d782c2630a0f4c47f08f61c220e6c6ad107d010e0218065003e00740f481cd023e169497681292212007c00e817b1c950a163b3861883bf34fc6b8842b1a35010e0f481cd154207a42d181cd2d1a1a0434486790e4e16943b885c503be010c2784237839e398a021d65b008507a62e38fad0399077e0038d67039a001c0e7863d1e2d07360e68771000e08dc3dc81df0eb2359c142866483bf073469c81cd046e07a40ef805115ce2b0c4358adf2f4265fc57441df83be168c2d2823703d20b2cbd081cd1aaa16140e681e913160b5a17ed77709f90b5e1e88e371cae245460285430e9e3784a1589271152154c20f8e51085636a42e38c128527408458841e9861607363b881e9039a1d6411b86650f720a162e2828523ca0edc45e85dc839b07a411b81df0b4a1dc42d185850b8e073445e85d507764c7479485712e3a20d41fc82cb05fa255a0e6c5c7046e07a40ef85a50b461774368971d07f20a4c165930b09c60732161c54327750a163dc977b144e0ef44ee41e9846e0a141f4800703d10a160ef9659000e18f45fe423783be0b842d287710b460f442c282370f6e0b0c36788bd0baa3ca42b8931d050a1d64355983305ae5e8c17c82cb13da0c3c4ab8a8b14e6187c4d1430f9e3a0bf64a189531306256a16bc7710ae21edc05c8a7507dd0b0e11b8285000e0f4416183ed10610b0e3ac87b703be1dc418283ef0dba1fa42b691e505860d049f582411b350a1611b87b703be1dc405c965907ea0a442e384c0846f08dc16b866503be16943b885a30eb20a142e2939b0ada17743688dfa85af08dc0ef85a50b460f443e183f505f20b5a17dc2fb05fa020216bc2cb148e27b44ce8ec114610b2e17f83010101077e3b883d1069a1edc0ef82cb061e1b3c45e85d510960edc1dd85690ae24794b0087590e12651cb0694050b8620d45dc8bab0d062e4a165c1df069a16943b8830f0d9e22f42b4857105961d6457d86ab0fb60b5c3838655141a0fc436786ab0e0e1f6c32a8a0d15f60ddc78e8baa86ef2bec78e86cf12c22ed4278871316ed0b2e1a6830f0ae215a43b888bd0baa1b3c0ef85a507a20b2c38187070f2e1954b0682d7141a0ddc1f8cf1d17250dde31a83771c662b0c71a862d00c614b46ce43779e3a2ee44b086830a5a018a187c1df0617001c6b341df869a1edc3b881df061e1d6418588bd076e4792187c1df069a1edc3b883d106161b3c45e85d510960edc1dd85690ae25c74b0087030e12651c357960d280a170cc9d98a5106a01dc102830f17362cb458f8b910d4e2e02187c30f175a2c8459d896b16e90c3e341863317150c2e0ef80072e3a07a61e8883083bf0d343db877107a2077c2ea875903d20c2c45e83fb23ca0c3c65d8b5b1a6e348c0bb83af276e15e2185c1e9000e34fa0f4c34d03be1d642ea87b70b4a1dc42c283f10d9e22f435587db06ee15a48f284090c6a0c3c185842f1a4a355c51081e909e2344a217c6cf0d561c1c27f88bd07f60f4407d87ab0a86128c9fb895309e22dba185c7db0caa1b3c3558707141a2bec2c289ed09e262944db8b49061636621f8c34d03be1dc43db8759000e47941878cc71ab60f445b380fb07f60ff43f486dd1859077e1a687b70b4a1dc4003858503be34fc36788bd059615a42b887030e0e1e5c32a84ff2c1a283420483f11e3a2e444ab8a7d140e14b45b843f19e3a2e6a0efc34d0f6e16943b883d10b0a10bc36788bd0baa0fec2b482cb0e0e077c27f84e8859715a4357833907e1077e16587030e0e18d4b00830f03be37645698e3f140e07a42968da283bf150c07d858112de2e2c5e18a0703be14b466942cb8b0a27b42b982ca885f001c1e88cc716ce360c6ad817717290d3637885a50b220d3421786650b8a3f8c69b8d390d56224c5ad8a171a7a348c27881c102de1d9c3698875184110be69b83d11a861b0469191b31fc634f44678d0e869b1bc452586f1069a164421783d116be357c72d893592424a54a7c93a3184a247e3d48d58885f1bc41a6859107a224d448f8ad7149e) (q (ReplayFast.packedGroup 6 0x44c40d3905e825712fc29940cf819e04ac0664eb7897e4292754d25b08ce497a5e0cbc10e0d3a8683481871f812e86228991c8c4f233c313991c9307177c29d8ba10c52260a423cf1d1b022f343b08846970b2e145db4ded80ee01ec6f64e978216618a73fc6db0baa38da73ac4f70f09001e00380c89cd70a4425a4e678bb25de42ee4dfbb166124c98c82fc957b37ec55e4e638d9e1b442ee4e518efe0e1a444c7b51e424b54358812d27da558c016802500fa031c728986f0f9210cc44481f69ca3204c3d28de90b563c3c77981871cf933e63bb8cf91359241e8bf914b20f65c8c48348479e3a211a106c6570419166e2ad84d50b8e166a71fd1131fc602ba71bc29501e23004c0794bb1b4d38d67538f01030a3b92225c44b174115f62be8ac10a6d2d3e27687c2908f2f345988b3d108e2d3a43cc46110f2145a6cecd9d250d167623393cd0b3938ce8f190e720f6452ca2f8e7f23d138be3e487cb059e17120f3c1e7043137361f98dcc9c57170435898389c371dc42d094f09c2b1dc43ac848900861e8a702cc9107aa3322700d68f194137ee6fd98bf22fd37ee0c481951fe137ae8e4918f030e40626f1c251291d37365b88a4a9b7b5e146504da99b5250cc6c04db59d8606348bf4ca1994203126d4d95f1c0a47e2650cca12006065c8734da38312434a483d14b120e439a6cec6eb2521366e89591af031a4992581c145160536667f390c9032245d2562cac51c2925e64bc8f009b2f179489391aa81cf45fc073907a88a7399c2294d938ee25dbc2c14a698cfe29a26c6d139030e3f7a6a7d1ab030e40d26a5c7b5023e33d60788cf49a0b1ed4078980b023e219a67fc4170b0533d6009980e99b318a457b44b5a7da04b403a8f4a882712d420947db8efe0ab2070c7db038a03824fdc7b931710b3e4098f93059d11a64fd846899a70a2414e869298a7314c6c04c6fa03a31bc8c9430f861e4fb264dc6b30d625f4260dc0370072435243ac08b2e2e4bb2234cc1b10ea051c85b446588d2326c942846524dd2b165628fd3030e4332562c191030a3faa234c46708d122064408ac519a51f6e0a887da99a7471c0a5814f21c111a6230846924e9334622e846324d9326e231846b24e11446233851127821672649c047008a4142642cc8907aa330263ad6d51e0931ce0a893d683cf07840f34ac9ace64fb4ab1966730dd26de2f28ac8849f093c4ef49538422254c4ef422d845a26da2cec4670b39004e07880132bed31be0c5910498db0574b884c4b8d9e1ab43db8359110e12dc261808d2d86124438386552cb6369c1814c398316448a551c545154530de61b8cce92bb01a403383a512b917a641b85e88ec71d8c4854c379b2e211c61b49b98d9a26e2388c5090e2110fe051843e9853343c0518be48b4755a42d18c7a982f2e1c6ad4c138b8a1f4a29ec6bf0a792f6e36884930f6a14d408f89751fc52dc67358c7b07ba324a1f2cb7107ca0f8c5ed4c09830a4112480c69712012dfe5bf8d8a97fb1d849af4be79a3609bc68e4b219642344a196c32d1aad2f262a285431a692f0e05997571e62639403c807717831c24366865c96432fa46438b211a6d2ef61738c20975702c409580b2972b24341dd902297270f945f84b8b805e1142464c5a711912e06493892b11522094570819f083e4b5a5bfc3e31929091e123848b0f622dfc38b871b253e63ca5bfc48b0f624f6cc6788c70e2a4c9a5bdd5c51bc522aeb0b88aa899f14a435684ce96f3525c6ab4b7785f21b4cc9b4b758e9e326a5b8ccb507be3022161c1230585272624389c907b216f25a4cb4918592dbe1ec8be8969330a46174b218fee355a13cc69d05ce091c13c4b1f8c7e386a426c84d30592c3e2aa8b0d8f060cea338c3d506221d5c3384ae98eae0c440b88ae931052bae1378d408dcf0f643734ae993861d7c3384ae79a4632045f18d0d0fee34a22cfc7590b3d2b8e64297a317cd2136426934a95a718146c94ac38cea16f638785bc957b474c80f818723292a660028a98955757344604aa1a07249940cb912a95330e8c3d14a93aa7a4fb22dec71b0e2a1c742de4a9193fe4cf4aa14917871a245a544c77329d202e4a134a8592661fd4a4a4a7d8dae455a4acc7330f4516f633885bc91231aac3ac85352c62224244dc0d91136560a3e8d7f3071509de1ef82768f670e6c1f689588ce31ecc338459f8b3e1f420bfc17f1c0129de05992ed0f8657dc26286ad14eb023c2644a7384ae609a0e3c161038d29567d28f1082633c440988ef494a35af47824a4f8da60be4be64a4ba20e474c0c29194946305c447d4a2198de471250bc025015e36ca506c3eb2ac127b6bbd85c48f8f0f7434c87c693ab305c6b347d587d61f524dbcbc11acd268e1d183f8933b2aac5498ff9030a3f324c5c18123891d363a692649307297c77381871ecd25be190964c8cfb19f4342870092d710ec571422394aa088c9038225245d131e2638f490165131e2638f7092c755ec35586b3060921d64fd8c1b21c108b65e0822c8a0736dc72d8b96845b34b42818d1a844708b411148138552107c409450b9bca35c42858d80861f01f403a853a835f06bc84f915b035a46620d7c30f20ce06bc82c445999b21162322ca9922fd078e0f18dc4885319142148b0c836321d48eb887522f206c483b49618356) (ReplayFast.packedGroup 6 0x1e0708015000e0ddc22681e719360bd460984b70539079e00a80e1000e0ddc22683c92aa604441948acf2f5a5e1464d81cf0f7257f42ee85db18261f3c02b84d500da127c26184b70cae26340f397872ebe21d41018c712d5e220423290ef04d2088c6d497fd0a160c3c97d41e78e4602ac9a1826711d6530401f81e7070d1136aa9811902221ee41e083bb0f920fac39297d12ebe57dc03b96af0fc617742ed86df08990f26bc28c9b0f72398c1dbccf50e0d0dde0708007002a368c0e783eb2ebe5fc4b8b837c855b1b3c1bb429d8f720f147b740078b8e001a133c5dd1cea176a003cda3039e038400a87b92bfa0f24003837d002a0eec1e484f7276a03841fc83b701560a741e0808b0f7256fc5dd95d10fc61b7429d96ad04ce0ab227bc0e1002a1ee4afe83c9000e073c1be80e1002a0fe414e8bbb0bb9001e00a83bb039e5c2c4d28b3716d22d9c3a5800709c7073c4d28b6716d62da45b6876112fd0f2600a87b9076e0f04bbd8974876f0384ad786c12e2e073c1becb7311690c3e0c9911f0bca4492133c11102f505fe1878d6881c313dc07081cf1d063c5c0c38efa81c30384133817f09ee00541908b1907920faca9d8305039e2884193cdf316cd03860e784f7157a00541dc84f704ce36d496a81cf0f7254446d995632ce62d841db95670f961f24193895d0efe0df407085de876f005427b817f1b6a59cca9d8a9302fe099c00a84f72a7654440e78b6707f236cc1dc83b71b6a1ee4423895d09c600ac096484789ee0054a88877f0bb503863108a211bd6211c0708f8a92bb1ee4c3744e3aac64b54391872927da0e1c2e6807d00f601d410c86b52612260a133c4f709c64b540e78f69039e13dc55e84e309ee00544ae89ad13da1f2413349ed839e36ca4d6c95d002a0ee40e784e325aa13dc3dc8db31e3a1f2c31085dc92bb13dc27181cf1b660054a9d92d5039e3c741fc80cf09f64de42e644e389ee36d2223c201053d05fe0bf96490029099e3dc87e530dd05fe13384f702fd099e0e784f7118236cc13389ed002a171c5068327aa76111a133c4f7002a27b419381cf1b6623044d692d50bba1ee436884e31f721c1c38182570a422574a298267070127b62ee81cf09ee36cc00a83b90f7227b24d6c7cb2709138e368869309c61c1a423cd8d1d423e048c38187201d13de27b88471317182432b850b1f61211e27b86790e4e211c4c587ce832f5a9c7348f05032e3a8a4c5c01509ee1cbc1dd88bd0bb6262c96a81272cba01f43d2834c9317073c58384f6908f13dc4238f5f0b023df2423c015039e13dc42382a9083e1724c5989758776399a27bc4f7039e380227bc9752f5a00541df83bb16a21f2427b85dd0bb24ed43bb89ad26e615dc3e8c7d1070913de5dc801516a20fac4ba87c90f960eec1df83c1039e1ee43108bbb15de2ffc249968f13f6263436d84f7060a176c4c591e513aa352c2bb857f1f25352e4d28df30c7a38ca5ffc5c512e92eee27184ed13f52ee600a897507760f043dc89ed1ccd2d462e3897494bf1d449324099813205ea500d441308525d60e78280908f5a3c3edd6691e210e061c0966304311136b3187da8537549c14d430f976e2ee45ff8bba85035a3cc5e40c7856a0ef200ac015018e0fbc0be820d839e12d452540c7802a0fbc423401582fa073c00a80c7023e2dc47758f05151e3a040e0844a818f0a0418786b3018e4b5400a817d039e304c3e995132ffe12fcab193ed00fa25d4c2b820d1402321422685d90f0a113c36a8d4b14be191632291aa94bf062477383f0889b073c0be8015061e1acc3e98281182612fc06395632a263f0c9f6897530ae2804642820d0baa39fc702858f089a36749d84a01a5f62a3c8ca420d861e0a0435980150fa6304c25f89752a261ca406395631e561ed496a85dd11da08324bac6b31cc6352cbe64889804e007401282531401211e0e7817d15791146740844b82e22d7a187c17d002a073c2e38e7a850305f400a817f839e2af2063c01502fa073c52540918d5e1b3cc0780f32d2100561f9811f00be0f440be81cf14be1f2400a92d52ac605fcc3793ed025a17140168025012217743bb85d8812301d403e8731023e124c47680c701221b6c2ea877508a213f2048c5db1e3a112c048417f82fe297c00a956325aa0fcc359811f00be05f41878ec109da13bc27190430b8a147c44487310ef2083626a817d039e211c2ed8f1d0ab6112c106417f802a0fcc52f87c9023e017c0bf8edf30de398cbe6828112ea5deca5d87770bb918660b88b5082ff00541f98a5f0f92047c02f8edf0a3a61bc73387e50bb9005652f83f30d66047c02f817d039e1864735829105123cac7608edf2bee005436e86d50fce195c0818d8102fe3a4c75e863d20f6224c15a8b30802b073c2ee88ed2612103432b8ebd0206005276fc5c514bd3b0625f8ec09d87365c719d44d1c6511366c08d4d1ace0fc4226461987e61acc08f805f0c3239ae0be8db5839e230252fc3f3023e017c0be81cf1b6a3b0cab193ed00fa615c6d98e6b05123b7c5b98a8f1ad2297c0bf4edfabb613b41874ec382fa073c74a4db587e6017c0be81cf1b661acc08f861985220a247318cd32f9a02341bb84e30c31368e0e7968f0e99292e5258db51b46439a760c0f3025613b4c074ebda3ba443c0c2919a8a67)))) (q (q (ReplayFast.packedGroup 6 0x8240bf82df000e001400a86cf03f6079c356870683cf079c3db85cd06b2024451541fb84121edc0bf82df000e005436780f304d21f0c43383590d5e07ec054851d05a217643bb89df0c650b7eb24817c85a70a34b1a42d1803e019c094428f81e2004c4334209802a001c00281e70412171c00a8e7a84d303cc25f886684bf3b4c789420982fe05f456787b92bfa001c18d800504125e142ed85dd0b8a4c0425b991c841300543a641e78d561f3a0bfc015157a00540bf81e704125eec2e3420982fe00540038005041205f42ed81192ac908260be95ad263505fe0bf810b03ce26fc731894f0d561ab42e441e7802a297a0bfc015000e00140be8e632bea40844bd820902fe37144df828f08360dba0bfc23b02fa0f1400a940f03fd034e6b48add0c722b7a049ce231d0a2fb200ac1cf002a262c06980150d021a2c39e800702fe047c0498dc903ce3f2407895cd18d60d7c181836d06e20b7a0f3c3e9023e1cbc344868b0e7a05f472583491432026c16280eb1b9e0e0c18197a9081a09043a14093802a034c003817f023e1a0439e86790c1a024c3818559147d05fe00a80d30b8e05fca0b95cd14a905feae687da81a70054069898a81cf1f6ccb18a5481271a0433c80930e0501a603580690c2d034e00a800701a6039c1a481039e2e3afc0c281911df6658c74140e7802a3b34069c0150d0219e4381870721ee36e4ad240939b721c1a00ac1cf002a024c3da93c8812b6474313973f119d024e069800705a2039c7e48aab000e0b440738fc907d205fc0698015000a079cc9a86b111820d241a2977d04d2024c2ea877702065c6403a86590129024e2ec85ab0c423da404987e505a6097a0e3c16f02da32fa081c6cf2ef2071cabd870681cf001c168817f000a079cc9a86b1076e12dc07381030aee0ce2081c5d90db63dc403a8e5c81cf079c00382d1326a0edc25b8015272a05fc08183e901a6001478e844d0eee039c1a483452e324c0403e807b00ea519c26387e71be1039e52b8007000a039a226ca57061216ac322845123e50ede00380d3000a23041a295cd2efa3c74134839196d21f645ad4187a33647740c3902685a305fc06980152a220fd20bfc0d3002a001c002817f07d2176c0f386b10bba0e441a483452b9a4c041db862105a239421dbd9350efe0e1c319931700a21034265939512a50e4600385db072215fc2bb8632872305fc00381e7002a034c4608f7b0bb664d40028f1d14ae039e18c80e6865310bcc8e41e78b8a079a16bc4f505ad079e069801503cd0b5e36884ef2eee1c1a073d3010ab623047bd939509863c74784839101c6039a101c57f0aee25da0bfc5c7002a0fd406983d11d2a36cc0f3817f0bb9079e1db8e9482ff19340bf40d383ce080c00383492b9a034c3bb94af262d034e00382d70b8e034c2ee41e7800e0b5c101971f0b8e22d42c7928e81a7080cae6971f002a0fd475280d30c9a22d40f3978d16e5034e00a83f5040656dc03a975f2e3e001c1a28349116a2dcc5dd80d30f15099e22c8b8483cf26942718b690e8a2daa069c007000a0cacbc682670dfa1be402b80d303cd0b5e1f4817c8407080c003817d07d2171a101c007000a113416b8015000e00141fa831b317a658cbe8975f2fe2080c487924713aa0ca45b942d7800e001416b844d8f9a326cc5e42d7802a0fd4c5e97f1000e0c6c00285db23ca0df20e3c0ed097905feae68f7b0bba2d3c78e817f16e60b5c0e38c4c87931bd49a743b7945636ca0f3d03924a24a3c0f3929287233c2498091e51d850dde35684b10d250ca68f295e2861f119c66842699a9e47ca133d1e52795079e01a839083ab1a1c347867f0ad103868198c39235100560e781e7000e038400a83e70c461edc74b95cd2bfa3c748fb8451235d00560f3800707da03841f3801501de634c0ea815d063235d200ac00707da038400a82671f5e176c2ee95cd2bfa166a133c007002a03841f38e96802b001c00a8e9483cf079c00340e1800e0fb407085c713d9079e1f685c681c3001c00ac3e702f9001e003801503ce038439e868b079a5a240e782239e2e3df40c98ebe841b0aa420f97d12fe23aca0f3c015000e1a04a8a80e1000e079c08f86790e4e1f349ca8f2b0d0218344c587070e020d34056806b08e6009470685dc83cf0fe4070800705220a5c0e786810cf2262c38387031e2e3abc6738b0b1cbe37b425f8fac81631aac1db40078162001c070820d002a001cc0680b184ce02c2081c6ab0d9e080cc4b40b1802a088c1f580e1096a088c00a81cf07d6001c07087b92bfa09a43e587c9272a079c78480b1096e176c2ee84d5131a0c146388e9313aa156c3dc83212aca47942bb8d971e3a241a058c0e1002a088c1f58269272a073c00387b903ce3c243e596851e6202cc058807900ee009c012825d045a27bc32f8103053b02dc5b341e7853a079c2ee429d8f962f0a134c1cf000e3a52133c0072a220052111c5c70445069644981ab034a41a2111c223000e073c73d4223802a001ca88800707f2038400a87b92bfa088cbad8291039e0f442ee8e951c7e4de496a84ed30123c7416b8b7302fd088e0708015000e1ee4afe9511039e0f4474a92d51bda3c74ac291af216247dc8b280d51e2a3fdc5b48b6d152255fa101c6cf0d5a1f0c283870683cf1ab436885071fc5) (q (ReplayFast.packedGroup 6 0x18c006879d00020aa420f86890cf2061426681e71c2a010c2e6828d1ce5079e006806302c211fc00085ac832318247128c671bbe2edc4cf8e52830b00340b0847f0f3a000439786810e7a19e4304872701ce0b442d68f1f00861c1c1ad823d1b29039eab1800c80c70034000872f0d02018c0cb8e4b0086020ea578caa80c700343ce873d0c1a020c0068f890f3a000439d867900c615c470a88f901ce171c76b40e7801a11fc000872f0d0219e439396852e4e3c7c73887071c5a56bc0578421004a099cb7a8de880c759fc00680010552107c340868b0cf21824aee8d950e0e018c7598a5501ce5b9cbe840638d02018c32885d880c734142e6400d807a1cbc39387a3001a018c1cd930280c73d3c00680631c62063a031c00d00c638c407ed4831e21018e006815f0e5e1c9c3cf818501fa018a0c2c4bf01e65a1421e40fd8cf21c9c08f84b506921f3a031d6830e5e1c9c3cf8243001a4f140af87810d161cf433c95cd05a238c409483cd004a03f422680f115764c4c031845708ca37a4b598f68801b00f400640838f0e0d7c041835c807b00040e7400d8552182400687db1f462954a0b803d2f1a1e940078ebb1e223b547c88e990aa2157c0d38b8e807b00343ed8a55041a0aa420f808b0d12396439786810e4e1e7cb488e2c801b000439786810c121c9c0068173032e392ca5785c50f3e1e8c84187e9119a38a412188b7007a3f8c3d285d682e74f3c08f939482633a3474781851d11020e14b81fe801b0004154841f0e5e1a0439d86790e4e1e7c00685c7023e1f3c717975f2f0e079a006c72f0e4e1e7c3d1813102e6000439d873d001a0d2c2ee858306da33e2006c72f0e4e1e7cb4187a3026205cc2ad8e4b023e3dec154842108c218340c6808300021e0401d873509aa2b042be84450b8a00342348de90dc6127c2ce895f176a2c8c39681ef1e5905ce725811f1ef60004304860b2e7e2b042ec4131800217340c68e4b098e0eda008d2eb10ba0042041c29703f9017639e860d0ab20102000c1fb00ba00042f782df0261000639787270f4600040af808329d2049a041c7270e5e1e8c0b980018e5e1c9c3cf805d041207ec2f182a9083e1a0439d86790c12182c0cb87db1c960eec2f897b5059e172c08f80011f1e1b8c84480830696173cb9f40839c961c9c39787a30f3e090c3c082a9156e020c863883906e233c42ad81911cd23c347518f0f094a05342ce419188ea5b5c0f686e90552118401d88bf0b3a0874150408385521cbc39d800d08d2160c2f084d515820b140418e691e1a3c2c7878ec5094a12f2041c00d055200ec23a81ed08c21454396889f043a4f847a28ec7159a3cfa000c6790fb6392c39382a9083e065c397873b059e172c3cf860d023e15643d182430f021a04304870718d2200c45b84571e062adc000883906e204442ad817b01063c5c23a96d7041e3a9c0c88e6e841f0aa401d8451100262344058e7d04fa3cb2000cab718d21a0433c87070fb6392c39382a9083e065c397873b059e172cb2783bb00761cf439a86090c1a11a41c587d10b06364415585e12aa2135407e820f00023a8c7878efd2456311a107c2a9083e3b247aa8f51084e083a000c4750552107c18e8ce5134e12942ae8225000239f218ec2a9007612c4bfe82ed03bd017610482a9083e017418e85ef0bea558cb8f8eb309290c7602e828d0e4e1cbc3d1805d02e70824345873d1c620f3202ec05d0bde3eb202ec72f0d0219e4393879f00ba5dc408f845931ca38b202ec1fb02e60d142f8868b04121cf41e687270e5e1e8c1e7879f0552178c01d86810cf2182418e87071c6a22dc71684571e062adc26380b32e4e0a5c02e836d08d237a41b584511002203c4198edd1d8a3bfcb808e8e898f1c9c39787a30f3e1a0433c868b0e7a0f341e7831d0e0e59aca7486810d121cd41fc836d050d0c763408679015a03c446d8291003a42244d1417382e65dc44ec417383f60c74393872f0f461e7c10486790b9605cc81084c701e23e1412192a5266d131e0fd831d0b9605cc04596c30e5e1c9c3cf87a32dbe11320b9c49f03f60c7404596c3282e11a4393872f0f461e7c12182090bc61e04340873b0cf2182430683bb32c636bcbda8707116e38b4b3584571e065d7c0b98ab70b0609842f084d520fe0aac258800d1d923d547a88f53097b157c28844b1801a0aa401d885b044a3cca24ad81f145508263938fad0e5e17bc3d1820929d259ca232ce911ee63b2c5308f6c889b1a0434586790e0e38b476d420982fa08240fd818d089a03c4148845907e911360be81fb031a1cbc3938fad0bde1e7c2f882090d0219e4383844d1c5a11620c6ca512d7a3b740c68ea288b35dc408f80b288a3089410f8f1a889b3eb42f783b7a9d20fca1a2c72f0d021824393879f0c061e8c23e8243119a03cc45b99372d0a4c4c52a431d8e5e1a0430487270f3e180c3d1847d119a1b04c9b88b6841307ec0be81310bde08220c7d6d518ea39a40c78edc8413392c393872f0f464f1433c8e310912082463a42df8fb60a3639787272e3e09a6b5d87a283f717dc94d87270e5e1e8c0b185f903f50826730857283f71a0433c92ff2fd2079e3838e2c82ff05fc10482df000e005436787b703ce03c4147886706b21ab40469665051a369c71b84950eee0b4418e80b483cf) (ReplayFast.packedGroup 6 0x370a0dfc19b081e06fc43c41ed9ac205cc2e78b6d29d207b20f7c0992aa613320f6c16f03da53949b4892b292e531c65641ed83da1a7c70541ed82de370c6518579031f4cbca2c41738b96063c0b941ab9222199a0b9c1ef0356357c0d585e109aa127c0f68bcf173605cc4b68969174e150c2c48749106e47cc94388a5122261fc2d2866683db06ac2f0849302de0b3c6c38d831aa200043b0969526d224e4a7f8c311a8665e4527858902fa15cc1fa9190835717840f6827105822d7c1388d5d016e1ab4cac86351a6e351c0008761035507b615482a1041a36043688001041a350456b81ed26f207f20f7c5e11b1635840f78b6d00020a7415888cb26d24ecc49594d11b0a1b445fa8b7726f221940f841ef853a1a641578927124222a49c382b103de2ea45ce91f32aea5e7216bc7612c2906ae2c492f11f5247ccac782d7035642ba16ac58932650b06a628921252a09bc1898e20855309fc150c17328fe2e3c54f8b98853b1d143a78e1684ff05bc08b418f8002172c2f0818f0d5a075c7f186d12caa004c6fd418f853a063c6c58d5f29d22dac45682a90d76360a0c7c2a1031e356ca7482c0831f09fc5b3818f02de4b844618ce3330233ba13fc27f022e05bc5ae42a19ac221940be81e529d20fcc8ca429da9d20a741508d5f1b162dac167c16f0b4a3542162c0010f7263d214ec29d1ac2299c160c27d12424a541898d46853b0b0414e8117064205ac0b78b1901e60fec3fd98ec85832dfc1468db712424e1c5b682b182de5394b4a8df6855f580c6a242a985522d4c5188ba6855305bc47d8df519e6329418883d501f50a8605b8bca851b02dc5e6428792561f1a13fc6bb022e660452e816f168909f6a6283ad16e909d638694c4846f0004368867f0d2208da133c67f0d0e1c02123c1711391090e0518a42846f0b5c27e4233805e009c24e4223838e08762258b42841f1b1c2018246841b1d843a292a12f7d0826004827483fb2e4c6c341fb8b12538408e8ac4826304c45ad41f1986612bc66641ef97a22e742c48ba883db0f7465e8cbf153e3322015c02b007d033eae680cf1e39079e085955083cb05bc54d41e385aa0e1a0efd32901d7000407582c0839b05f46e641a58d720eaa0cbcd41024632420c8c26d2989063e1ee8cc6831b00043c98002830b2df459f8b33308a2c9a0b9c7610ed22e92098cb690b122d7208fc0012c79040e395895881e72dac1f18b3681cb0a54c0540d3880232ea049c0010f3214da047c3fb0349022670d8e1480d30c040e64063811e104a030c27f03c501761ea89c280b71ca415740499d720d62020c6a114c900f6200872080033eb401e806700820194ba4803d27e20004034805300a2013c3048fa71db23b445588f94808300f400e80492d86010401e8001002a40840c740498082000401e806900d6005402d96cf00ba012202dc00100d2014c027860927e25a0c55680d311c90106000803d00d2014c028806b0c1a17bc2f8834d008250c403080e51efa55b402d40618be2000401e80690bde01ac1a680412862014c0288dc901c901069f8800100d2014c0278609156a2bcc5808f9d11c9004600887fc807b010433c872700790176000873d0c1a001c0cb956d06c100f63e7803d0b8d010601e80408093000434086790e06262a020c001002900f62f885ef0be600f402093990091010601e805d008219e439381030f9d010633c811f00021a04020405d8b8219e4340811f30160004059807700f2185c382943103be0aa201ec5f30079010630487070082195c049405b9e2e0654741403d80b600f402e89cb1e2e3df40c48efa80bb088c01ec03d00b7204c2e5403d807a38c4024d5cd1d9a010600086810cf218243838657286259e46c0403d80021cbc34086790c12172c01e9963295e1c1c3f4865703e250c405b8172807b1a0439e803d1b920a4407880492c96236c0204049a2a6017201ec49f007a018c2f180010552107c34086790c121c1c32b94311b0259e4079805b06e21924030804915e23cf47a340618002182434086790e0e195ca188089055200ec03088a30a2e3e7a02dc49f07a2018c2f186810d121cec39e873502360a1c02d8de917962e5c5928bbf176204c4210869f15aa27c444d41738c122f145e5837f177d0396154841f0c12388c119409381ca024a07ed5dd0619010e2d0804281271a2c33c82a30552107c04940f38e5e1cec39a872704760d1c0f240e58c1a5672044c3a91e1a0394780408389060ac2031c2a908c2118c7cc403dadae5b72006cdfd1b82383c6fa89851735000601e800d011203cc04180f30112018c006800102e65c7c07e40f3801a02240b0806308f60004073c0430b5902260318089032e0634bc28f751e22064c75d4089801a0004031847b008602244e087db01e61cf452a93ef06be08da044c0891c9652bc006800100861cbc3408caa811300040b9806281075c7c0c740638106018c48d80e68107003400086790106010c24485c70e99020e000872f0d0202240cb80831c950226397872700c61e84006800101120034000817d0bb2176c42596c51ce1022634086790e02063421088db1bde022473895dd03090226340868b0e6a5b14044837106da0b620c2c8db0e5e1a0434586090c1a177cad387e915020db416d8de903222cc431e897880c7))) (q (ReplayFast.packedGroup 6 0x166c2d580b704de35cc5f887f71921166e5758d3e89131224a74867f03ba166a2d2cbbf167a1fdc592459b9496326c650459196c62c743fb8b368b1f2f5c2e18ae0851b080c6b0828d0b3635142a192dd118a22a42c783d107d20fac2d28b411b122ca44fe8aaf0ffe2ea22c7d5f525ba231445488c7090e163c2c886b304a25e8cc098cac8b2316442d5c9552a9116960b78c95024620745fa459b9a8a53a42c8d2dd118a22a464a858f8246261c6bb457f82de18622bec90b02462c3a2b4cdbd1495159e0b894fc8abb53f4a72453b82de05c45a24537a6b626ba28bc8d726e114564e887a6840717c400140018002080a288c0011111141e00095ec81630004058428f80020a3a1e4c00107910dde0008376855b00041564503800237ea048c0010121075600081d482ff00040bf44fd8002334a27bc00118d913be0008a7689c7000454444dd8002258a265c00111cd0a0e0008282898f00042c842fd80020bf2262c0011b4d130600084c0897f000431944bd80022272258c0011ee112760008724892b00047c9447580025caa232c001301d116600089b088a30004c4b444d80023772225c001157111160008a78858f0004163443d8002234a213c0010a6d108600084c4882700043f9440f800218821dbc00113190eb6000997887570004ada43a98002263a1c6c0010c5502e600080b887170004433437f8002141a1b8c00126f10dbe000986e86bf00049c540978002025a1aac00111d90d4e00097b0869b0004bbd434b800225da046c00101190d1600095bc86730004b8c431d80020dba16fc0010f290b66000970e85ab000437b42cf800258e2160c0012bf90af6000833885630004afb42af80025802154c001254d0436000810c85430004791428580024c82138c0012685082e0009300839b00048f2418380024c2a079c0010d25033e0008740816b1dc454c402b82de15e2009c5cf00021ab42f084932ef61b447f182fd00264a6424240038056357c2e580b500560a840be85d10ba634dc0018b5f00021d3c0e687b70ef2243c06786cf326e22f4170828f07f632fc0b68ced10a2351c6128a2d049621bc15e88a903f6375a067c0cf197e0b546a3400380562d7c00080b50eda172c01582a102fa34dc3db890f29d20fcc0018cbf184a03cc6ad40cf98c633f40798d808057033c5b580cf016a0a7474885d304e1000e35686cf2caa64dc62595cd000604b4081802a819f02d406782a10306174c48785d11b0e05bc14288cb276620bc46288a91a86332c6988c3104163542150c0b5053b101cbeb8321080e1de42e8890f2a224ed47f987d1104208620c1c16f0ba6174414288cb276653a4487817316e230c4a878cca82e7243c3b695152a22101c19086d52f5a3fccbf9829c819f02d42e580cf0ba200043bc82a902fa05bc3db8bc902e61b3cc9b88bd121e174c170828f07f616e446288cb11524ecc0c182a109160abc1ee93df0cd22682157ccc903f632f2150cc1f145a32e20c1ccbb1a4630841ee861e82e72f240b7890f0ba616e44659369276624ac15081730e9e0abc65e8183198d0abe51687c718590a861508d2c855317443bc8407117a0abc154817382e634d2157c779080e22f42e98d2305531d3c0b794e526d224aca4b94c51ae105ce69f86990e163502067c16f016a172c2e9817302fa243ca7480ce8543348c3e38cb882e717443b6884b2a2a101ca8883210daa5f5c7f987d11042159a079c6991321033e00087b7019e230452584b72d8a0fdc732808f0fce466a05ac0b501e6357a05ac0f3016a05cc1508b6b02de173c456828526d224e4a7e88d519b50a8615080f316d50a8607980b502e605bc2e7828526d224e4a7c8a02853b2bdc3d342858af253946e040f3816a03cc14e82851aba1d8469298c512661fd45bc429d816a03cc142827f053a0a8449987f5292e2d8a150c761318a2d6214ecb6904ff05bc106827f123a16bccc18c2f0f523322142c5cf02e509fe0b7820d0b5e371a13ecb9f316107b6a6294971c7507ae0cf819b01b631ca0e6c3dd197d03ce0b985cf01e653a40e695cd27da04b4b398d93128625cc016978e81e705cc2e785cb016a07ac0f686ad2caa53a4079862d04e22e0c5d78bad0d8e0d52138cb6316b6196c5ac41eda9d20c84079850312424e1c94a8b5f01e61f049ba8b8902d663b41fd8b1883d705cc2e785cb016a07ac05b86ad2caa53a413881ed07c6321a0f6c5cf03d602dc356965504e20c840f68b1907f6355c7568d5883db07ac05b86ad2caa34dc31685cf02d64d6c0f6838d190e355c6ac81230d3e22343b3877b124e248438f8861252a2e0419f94ff326e647c94b427184e20f441f192a51902302c6468c8308060a12138cad72f7e4da4495888d1a7507f6088858283db1ab4b2a87a70ca65c142278d93022207ba0f5c27f29d224d413e40b5816a362a0dfc6ad2ca902d62e581ed02e635845b681fd0b9e0a7424f85e302de35142a194e52a82231c46288cb26d2237c44b88a9104e4ecc4958d850d5a34cc5fa877f16ee30cc26e8353145a333419080b516fe32544468123037e2b8205ac0010f7200141f3981f12ee35dcafa80b52b7a106c34f81eb2aa6645c26641fd8b9e0a743718699298a24849c381fd173a26545c641fd82de539414e8e13298a24849c385790b9e) (q (ReplayFast.packedGroup 6 0x1aac36785d102fa1ed43bc85d3121e22f46918c2108122f242f883fb0496123405d80b1160a06547da418599761c4c66140a18142170468980a116be02840be87b5197e05b43bc85d3121e34dc6ad8d25184a1a6c35e848304960614bd18c8702460f5418896b11dd23a7c3e4836e830b30941258d5b182e2fa45b7884c814317040c280a1196e343c5ab8c7f07aa0c444878c1d07fa03ea050c5c1030a121c2e9890f01422cdc5b38b4316b22cac1ea869b02e21af41258ac2814305bc0db8543302e231446588a910c2209c9d981eb03e2048c3ab83d506222894570833b0ce21554a87833d1046066c21282270f06266c0508b1a83e3323c64088e1181507ae65c81f12d36303a0dbc16f090e320c65d8d3f1a4630841ea869b0b7a0afa0c2d7a3030a2f842e9890f1a1a30743188cb716ae0f6430f4185af46174c48782bd0a7e06145b38b43163a1b9c5ad4185890e05bcc0888c71196223c9d981eb0d52028c255818503e21b9c0db8c2c83e332e42828cc6830b061469f41eb97aa2f8c5f288e117dd06c614e8040830b4d2c2e98d228083080c0c281eb00822d7c020817d1ac206c465f8d37080205b4bd18c8702460f54188961910e64ecc412893b033e02740f88d5d0ec2061cc40840d321234920f8c9b926fa35620d8c5c100823584355828d1a6e32fc2008be9257606c49d9893b2a664df46d089b91b3d06c6200816d02fa1b8c95d80a30d52092442c8871128a06c44478849006e154450f982d04f612b425482252b2d01062e0804116da07c45ad8b4316ae5e8c2f1985d1196209c46288a902e2150c59b81230eae0f543388ae1104615540cd87610ed210940508c7283e305f45ab86ab051a2d6c3da8b43163a05c4051824710461adc08e8451118101062e0816f03e20824a7288cb2766090cbd18041122a32dcb0c8c7e808305bca7288cb2766121c244840109c2230c0208c8a891305bca7288c5115231ec09189871985090e0b781f102fa0824a7288cb2766231c44786ab0b820a344618bdd196e05bc0518243091206c2146c3d1195e168a0d8cfeb2e4e639449781b0841305bc2e087b504125e8c14689310b761c5c2408487192e0d4c61b428d91964ecc6419509197508260b78209199e2fdc95d83d910e64da449885bb0e2e19aca1b420982de121c2dd88cb2766034c65d883b17c907c62e08d21051a5e8c6a2854302de605c46288a910c207c46598c950246155466682091b1107c66a2828d02de605c46593b32f46150c3ac853507a233340f88c9532122ba4699428d8b8234846a2816f02fa605c14689930082341a146c16f302e232c9d988c7111e121c3da8bf501461aa45a588230956154427f8feb03e21b4c0584209961a19c20f5c203030a07ac2e085ad2ca22c820f5c185040607ac10485c1051a2d5c2a185ad2ca224c446388c526d2237c454886112722f842ae8c7f02461d5c1ef85551a3a345c0f9878d2a01157635589b91a321d9c9be94ff07f6307425e97d706be106ca9d428d8b8216b4b288591090e150c2d6965102de24c446388c51196223c4548827051a153c1218c8b07be1692244c55110450a362a18931118a22a42c74209840617046878d37040617042d68b5b090e5944355816f0b76231c9b488df111e24e4641820917ca028c35484ab09fe35043b094ff18420d7c33e86352a0234ea104c48702de16ec9b489391196209c4638849111e237c3c0853513720f443f78be501461aa4255819d037a285469e8d3b0ece54040f994ff041107ae2e085ad2ca22db46a28d611a4232545fa816f105906161018185051a17042f1848916862d7c5b38b5b16ae05c4373985d0a862c7446288cb2f4622a44138b3715c20f5409187570ce210942aa87610ed207aa244c489197e356c69b84010aba35741c9893325564aecb0c993c8abb1aec65f840129d2321c1ea83112c3200f44378d4710c2245c70d4489838e17042448d0f0aba32da244c1c7090e16ec4659369276624e4244859b0afa159c663457d84de332437388c317e25e8c702448982fa121c0e385bb0afa150c3ac88cb2766209c46288a9118e223c2e087b509125e8ca8983d1118631ec0918ae10ee6208c2528ac90be2432a244c54329d2168c244457d9976034c27094e919050a362e08d21051a2db46a28d851ac2362466685430e9262b437388c517ea22a443097a30afa3252146c75916da35146c28d61199a150cc5686e7270e2fd4bd1885f1929061610181850b8234841468d128b5b0fac2e1428d8b820a322d5c3e92bea16aa146cb571a1e05bca7288c726d2237c49c8be70eb2595c5f088a10ee631fc3cf86352a02345a13cd2a51859061610181850b8209e41f583e9164109e6afa85c30b562c820c2c28d040617040c283e907d609e42d68b5b16ce2da435d8bfc8b5b0f44243816f0b76231c46288cb26d2223c4548827127216b42cd427984060fac1f482790b222d6a13cc3eb07d20f4424385c102de16ec46388c51196223c42488a9104e09e42d6c543091312242d2c58f2a1a5782244c54304862b845eb427998522f9469f82792696308469185cf097a301ca9d41858b8257d424485c30b5616b45ad85a50d764b749af88c70ec2212495281848b8757d435982512ace5b9c4d485af80ee08e432545ad890e05bc2dd93691272) (ReplayFast.packedGroup 6 0x40c1b6858280d7168401085cb0b9e0144329864f0ee2277c046806b0107168402886530caa1dc4301808301ea2734539955e811b4d6c0bd844f03f9020e534965e80d701442d085cf0ca61954327853113ea17e409c89d10119018e0108653086e193c2e881d70b9e018c2f9866523aa358431a8d37010601ac6e889251bb1020e72389251c7101ae6ab86a10ece181c36384830c6a1d4c9b8842b11b24d5494a88af11e64df4406861d048a0fec26b82072146555c49186fb01d5018e02885a10812173c02886530c9e18d42e885a10042075c27f85310be219948ea806b00c6364c21c84170a0e091404180d91c9239347208ddb0d861a9456940d981b2374428b8dd281b3120c36384d9112a226499d8561101a38e2041cdf91bfe36ec3b3808280c710dca298062811b364c0b497ff089d01ae2f880510caa27d42d08653004210dc0aa8063b1aa34da028c0210c6a16842e88063009e1dc402985830e7e14fc2e7864f00a2294c5318a5b0ece2784c6740518b4200842e8863500c6013c3b880530b0614fc327805107f601ac9fb88c726d2237c49c937d152e4dc4576406b958e2b2c545875b26f9014602880210c6a01ac027804d052501ae4a8895712b61a8c4b240518b42013c02980511b25018e5368aa715b21a8c57e405180ca4bfa01fc6ad09261b447f1808d098a5992011c1572ede23e2010c023004201ac32985290d5a5dc401f8051000500fe010803e8047008403586530a521ab401180518be6126a011c02100460bfc01fc5ef1291008e02680210a522bbc513801f0046013c3b9806b0d5a127c0eb86e30bc61e043ce879907360dbcb8281ef08d203642ad8ac50b3a30ea010c063144e019c0328053003e0074010804f007e1dcc03586530caa14a40df977103ae3cec52780510c0653a417f82d9096e3a7406c85d10b0605ec27c840d07f6378c1e48edb07a2291c033806510d228d4026804f01f2314409189e91d5a275a07cc9711d5a259206cc799003e008c2a6831d00d31f142f0405180c6014400f8023009e00fc3b9806b03ae1684b9d80b92b620e1c19098630bde14a4356980906b20dfcc9b406380d65dc4294803f0caa018c00185a101e264dc36786d300ea06fc03440038006180a031d77113a6273c001403f80d6194c32a8529037e03bc031803f326e3f8c36780d9139e016c04089d102ae250c57b8b1511f2178206cc5f300d6019c031803f326e03bc29480f93011018e07781d716ee0a8201fc77300d6194c32a803f139a019cbf4403f80d61bd407781bb0ee6194c32a86350a5206fcbb881d70e521cac00287970f32021c09782ff01020c0c1478157098a0a0c01f841700c657d4bd688f916e220ac006851501b2133c6274515998a337c6708b45130a3352267c0d91b7621b45c842ff809e01444a1406b8a521ab433e851509920bfc035978285ff14a433e8515099e5dc4c3a85671236021c3b980f10d5a1c043698687092215f439582ff06065d84c60839d079a103217fd8750a5219f428a84cf01e2159c17f89cf25fe1e9a2c7c0292e690b4e07882d28afb1e7c46487a08acf14a433e85150d5a13243018567004656c22b3d8750a52145430185a90b4e0b2c33e84cf0d5a13242aec4330052599228ac5ef0f4e14540338163008114562f798750a521454180855d0ee21ce439481cb27c601022aed9590a5212442f04515b0ea1ab438086d30a2a5dc43d38003047e0194181451598225072282c6dd0fd113862d080c8895b12b458480f51d5512b68f585f9143a1c02254c10d14fd12768638474891b0fac9a685ac840717cc2f78202814f0c0405385311b565a42244c49d0eda1dc42ed42bd8a7e0af223cc0b906b9114602194e8882b544c5f644098082180a1ebc0c902e50cf62e08529326e2524c0487090d9a5c1423c80290cba01dc976433b8d561ed49a685c1326e0dfc4a440d987ba05c48c9403184a600c2005c0d909ae002a197cf9703ca340218bca6905b5070e3dc81c285c326cc4b7428d8f3625ba13dc5310a5e1452121c5ef008101a60eb877305b21c2453486550f2e1e7450384750d1a103419081c3023e301c20a83cd00d20fe20e1c3210ee600141cd81c308ea0e1a104cc07093907ee527835309ca4efa0f8c403184907ae0bb874f06220f5c3df801b124219ccc7441b7880630720d8c4270f4506163b889df069502c6197892681431a6c3548bee808302c45af80b1040601040d88d37030a05b43da85c101421aac04885d102fa06dc6a3816d0d561b3c6ae87790ba6243c2c488bd1a4a309420480bb20c906de2e887b50eb226e43b685d30f3e28f40c68d471ab257540db8d24830b06c465f80b1840601040d880a102fa02c40c241b7887636620c2c5c116ae17042e88cb702e21aac3678185036e1de42e9890f117a343460e84091a22347405d858920c906de2e8875913721db42e9879f1a22346450d8d0c830b170468740b184061ed42e080410362028435580910ba205f40c280b130ba231445481b716ba07ec5b487590eda0c5c5b141b7840601040d880a1030a02c4c2e88cb2766231445488c710a61ed42e086ab01221b3c2e8817d0ef2174c48788bd0e2617c41fd8707107a1ef417081b703d607ec57141eb985e533c69741b7a9d2322a048c6cf01226392058cb5b02e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4408a83aa81871b7c23282f72d0e030a16bc03d2ce60b5c36f817d06d62302061c6df01850dae0b192ff2fd203a4b4398cc85af10341b9817d083900f616b8759007a178c359941285af00f4bd185e3000d00f668a803d18fe0b360db82cc807b348435d803d2cae343c6898d1d05ae2d5a01ec03d07aa32da01ecd210d760dac3598cb71a3a02245ab803d1a210dae35d8761196e0c449e98b56817b0dac05e4389a9ca16ec2438d0e86eb0204b98437383b214e45b641e186420b3c1c381e104f50da63bf84be8357150c2f187610fb231043a488370bd2094c5058a0f03550c7e076845885071ddc141831e8413305c0a841fd841254ea0dfc34d0a3a00fc0df8484803b00740fe41b7803a06da06cc01d01b10d1e00e84ac800700740014203803a080a018c01d0061061600e8184808300740204243803a090a1a1c01d15310c5e00e8e0c862b00742964303803a0e8a180c01d0a4d0bee00e82fa8597007416542ff803a281a168c01d06290b2600e89f6854300744fa4293803a220a147c01d13d50a0e00e89dc84f7007420d425d803a2742040c01d138d019e00e89c480cb0074040404f9bc657ba026c03f0a05007e2b4874c803b007403380650395007600f801d02f601340278f1d129909661f583cc84a71fe42f3424f8da60c5a11bc6bd323508d63b6953084670c147bc80108427164c6b5420f89261ad407941fd8d6a03cc129824e83df314c0a841d187a23d8c27441bfa53208da0dbc5f30485060e48a8d20830308ac11786ee82ff3a0458583d516ca2db41d98b5e82d347747a6919a82a30c14008413f8592137209dccc12f5e35b2097c641163504662ee8493075a224207cc1cf02fd03663bf93a9042e074436c821304b2112425989f9027654a202dc4710bde3e32029d71700864b4a01cc2c115790046008805b23890046008918b01f2490cb8f81190301004607c924301b206ec0298f5d02d604bc0c48a211de20b04ab192352dde015c1a88e31071a0094901923100f2115c23b847f015e4bb401c82272476492424f8261002102d6b6180b5004a5bc207cc5850376014c92380f9202e288409f8195246a0054bb7814e81f3491c2c280f900a63d7408c918b1de20624ae69235229e00540b49241136e156c2af923d02a2043ca9c4169ad8602d4012847d287a1e9a0a8cf5d2b9a453c160909301f2014c2f28467136e2a3c2ad855f0bb6176491e876d09aa1b6c279834b113613f424f8baa8233491c0299553159e046487d8193246a00540a7c3750911039e07385b4829311cc66c8629171504fe80b91c5030228840ca970d246903ae02185b480b7073c029d24700a617bc921405380a6453c027858500b5014e92380530be24902029c0eb00a604fc92382d10081014e09f91c50302014c075924280a743ec09f91c501c603e49238f5d0b0a119c16080412126014c91e8af50f5504fe2f9924681f306ec7ae80f919ae34ac16081e7030103e60dd80f92b9a3a4caa98180825f038c06d80d52482405c51790928213132cb9040f9822206ec0848e9281d717bc92340d99eba05440a781430292490c918914f21f60424b92837306d20d0c2b580ce816b5b0c9ca94551d6e1abc28840a781fe0e2419a881681371aac1af401782e2291400b87170e3e4da4bd286730cd60ed2046c1712d2901ae298969080a320d41dd90988047168401187a700d6058c0288073afd21c22035c5a100461dc439c872927c6014420440638d52083a028c5a10ee2008c39c872927c609ea011c0230042344c02885a100c6008c0108d1f0042173c04680230c9e01ac6878d0d09464da45ab8d19127255043b398f317c2293c0db406b80d600842e5807324c901ae02885a10ca61dc42988a99004600841e8806b0469023601085d11a42008e02885a10046018e332805b8be60102017c3633199008e028864f0ca619543b885a10042075c2e585cf0046018c0398603005e1bec37a80f514e65fa4079805b02ae33fa017c5cb0ca610dc32a864f14d200bc0778af8805f1dc40408a9925fe055c1fc8d930d5e113c014802f015e363a039c0210b96018c2d085cf00a2194c32a877103ae14c437f86f90de62a6423283f904a2060c15182330401018e02886530ee216841f983f5000a02d435787a300ea14c418083470c0629a497782a2804700842e585a10b9e194c21b80510f02193c3f786550ee2156c2f180630046023430198e700e603d44e688fd2fd2016c39581570b0620c4227407394d201cc077940f0ae64954c4f925a80e729a432986550f02020454c92ff015e04fc0ab89bd281e01ccb138573178e324c92f8ea9117d0236031802302fa00842e585310bf202bc73c402382fa00842e581d7004614c437c86f30bf2119473c40838ae620aa011c5a10b9e193c3298029089e0144301808302c6008a041c6530caa281c44197e901d210bc534809a80c700842e58653086e014432a85a100d6180c041806302ae220c57c408380a21684afa85cf0ca6193c3b889df011a020a031c0510042172c2d0806b0c0606ec2e780630ca610dc32787710052113c2c187850a7e1cfc02d93f713ca27ac05388cb137605ac4138581033a4954252925a80d757d42d085cf00a2194c327877103ae14c437c86f3153201ac014825d012e113c1e683cb0e7e) (ReplayFast.packedGroup 6 0x51d45c68a83124e24ac00d841f1bc222a441284810aaa067c0cd82710b0a02740dd80411b9507f624581fc831f362c34f81f5192a3514a9d816b0452063c5fc422982d61a7c1f092b11c4e006c49486350916237c6f388a716f5063e0c7981c83fb54ec952816b07a2006a0fac2c501bd07ae6a280df03d605c45a08bcd06220f5425081f516522484446803d17a507ae11483a702fa05dc6a280df328607ac64a812309422a0c60285c107de464a0f5c229328635141d3817d02ee07f41fb81ea84530e9c0be81771a8a037c114929d03fa0fcc0f5c1eb04cb06dc8c94229807a36120fad387259a619c0fa41fd874e4a74a738a8326d233ac1438c5483d732a472a8e570d2e07aa06fcd451a4210ac06f81fd043b231445481da83fb4b7469041f58a8662420edc54315c1037e64c86a1194610ac24389e313ce181496e86a3277a65c446388c526d218d4114846b111e22a449584a72a6e261c27f80df029a1ff497581db14661b9435b8cb103ea525c65a41f58d561c020edc1db132e07d204dc0632ca201b469f406380da34fc10e80630bb609940fe80632102087469b848d0136343c6418d4116b62f940bf88c726d2237c49c94ff18421ea469e85631a75026e2e0893f0bc1018e0fe8007091a07f41328d370b9e026c0db992100c6343c19d833d0a522524bc998091d9e02b2031cbe516b630840318d2281371b4c04d953b067614da0fec53513721d641328d370f6a09ec01080231a1e07f41449369127234f49be83fb2fae1dcc190849d0fa10a260bf93f70a8a2e3a0fec77303f909ee10e86650b8a595c08c4265843a351211bd82b2fd108761bd806d80da0facc39821d036e01b401e82370d660fac3f5824584a25b9cafa85af0401087603686b307d608743e94237af4601b210ec1150b89081e463893726a616e2036cd3b00da351448786e3060a069400841738ba213840b941a5977a2f92036cd37034a01b410e8be50c6e34f469b86bb0d2e18145ad8237126e223c42988ef040e343c28684871466646413284aa846f2d6ca7c87a91841081e358876f0c6a1aec3da889711de081c17386eb1842095c36c9477111603cc21c8ae51a45081e35886bb0f6a08dc6918493111629f41db8245040e308420182ba843b1a5c13d890311fe21fc94a938d31da0c4c3af83fb043a0b4469a427b8d76586c37799291a1e1ac45f28d2305ce124c1db8c2084c7124c1db421d97ca5404641406d8d763504cb4863f126e23bcb0d8d0f0d6201b20d2c6971a7206946a087610e8e18fc10e87bb120621fc3098263190607cc5f2426387d20c6c3c4421d9a821d8434b8a11142a2f9417682e705de198c10e8c8307d20c6cbe4886b321d087631f87470ec21aec0f9950112122c7c48088d902a6119c94a831306ad069634b86e31a6e1ed43ac97711a1e121c2d58445034a2f9464180a316b605fc46388df111e540437584aa834b1b8c008865930165fa40c0c1b7317901b624f86970c0a1aec3d7876132d21d1c31f9573108a24dc49995950b1a165c2ca841f11be23a447793630302184c37698530f7613fc287842d034a0874240848f099a21dc7bd8a71150e01b454a421d91e216dc1318547130221da0dfc1bf0bb907663a4874b0e8e32720c4d5632d4601020bfc16f100904fe1a1807d0629034e355813f063e1c1a055c16f2d2900f624f86b3007a02ac08a97710b82034c1f5825131561fac1fd816b31da24cc9b1817f2a0e34ec5b187610d7658546ab417f9a823574c0e8d2e81a7127c01e8115059a5dc405580d316d209bc0bf893326c605665ac821d303a2d6a069c49f007a04541669771015605643b0826f12664aac0bf936301a505fe69b832d190d034e35d961502fe034cb0c8cba82b332440ac98ed12664aacb0c8cc882ff1aec64184a32c2a2ce20accb690802332208ac49f007a1772055c03d0bba00f408a80ab2ee20b342e08159065e05f4b51817f18fa33a409190ce82ff362464a8d451ac21d8c6bf4159807a04545b680ab0b825dc40be86e30f6a3a546d986572b9a37941608a7a81571b8c35987b507d6094419083cd254a1b8413880972bea05ec13d8111021612f4a968723000a195cacf80ab056205fc6f28e4e822b00f42ee811502b105fe1f592a506424bfc0e583872a7a0d8c9ac415995b6333208ac1152f46325208ac03d1f2e0f54188817f022a05620bfc03d1f2e0f54188824d042e2b4436c84972fb20fec0acc3af10e64da49354115874e0dca054c40d2a4100f601e80a9022a595cbd18006822b00f405487b506aa0454206837302b21dcc3d94159839e1dcc3ac87b5095205f475e411581525e8c3da83550d66073c2068373116a47740be811523364c240ac818924a505660be8289030d04560e791dd038205fa054d34d0f6a38ac3598493015612c436b80a9015a146c2e097710dc6195c7a040c383b2466201ed7a3007a1acc06183eb04a20c841e696e7047657d4b7487d5036e1712061c03d0dc61acc3da9673022a1c8c39587592d5a5abcbdc92ff01860564be7863b02fa114a0acc40d06e6408c3e4878e81875abc16080af08ca030c01380250dae10343e88159027a173c0034115807a1acc3da82d70582030c2068b5706d656bc97f8b1102b204521b5c2c100ea03bcb578773022a0bde1a29862822b)) (q (ReplayFast.packedGroup 6 0x744211874d04862d8202ad74d1541011e01d926103a24564012910701fe05040948133008e086c08785992d3222ec40a812506560154211816306f101560128f7f016a0b0407480551541043e094803b24c207448ac8025220e03fc932810f0cda06dc3ec410f83a2074c05a8422808f04a401d926103a245640129107028200dc0238357117e043c3ec4133825207448ac8025220e03fc01b924b160600ec93081d122b200948838141037a631c2cc8137117104a601d9261004a119c231846b036a497492b92672f4e312425c8aa0821f06dc93240c5836e1d3201dc03b0bde499205ac0251efe016e16080c4807700ec932400b88b6002a01dc0b50b8e00143ac8006804b009401d942324b900ee01d802503a2456402d9195021e034407a80e901de004484d901f035a04cc930814708ce058426a84d724b211b492b81291036207c404881108825be417196ea8253016c8ca810f004a03a484d813324c207448ac8147025105860e88aff22b104ce012810f00f200ec0d84129820a06b4099410fa4ca4e5c012405ba8de009201dc0251efe57cc08783692d450096012926123a607448ac804700b6042cb4796bb249604a42f182430c06297cbc686c10116108c25d817924ae24f401d846311ea2414008412980b65a3c0029265016b29ac2e3405b804a3dfc8ca8abd24ca010402d93cf272a5e8c05a405ba3a6499402081d122b2068497d8b60804b474c0e89159008e3dfc0b093ed02525c7c05c9265065600b40128abd0ade3ddc2f7805b069e5b0c184926708be495c3c082df01b600ec1ca924a842f53a496a42139f3646520e8c1d103a75d3493241bda496089c0de920c81c70094ba540db81c6036c06a925d203e28bc84d41d1ab9a292c40c8ca0837f573452541bda4963dfc110822b045e488c91a92672e820b1a0dac45d08c64964208925681d706d4300816501d506d623d8601156506c62fb8ab2830b050401b804708ba3c1a0bbc7590361006645a8b61030a05dc69c8019037e17540de87c507f607440da8d5483a305dc2ad8212836b53949b4892b119620bc5b095411a4e2d8405d81b51ac62fac34f987928b22c2a0dec5c702fa2d8454681cf22f63a047fb8a2d07ba4b846aa417780321f143678b610f6e2bec3ac85350d56034c02194af011208d4213839b031a34e46288123191100660df82ab16c200642ea82171aaa074c0be817713aa5e8c0e88d270af2330446593b3095d05de3ac8afb0baa0aac5b0817722d64ca482e80bb1a4d05de5b08e811a4e05dc30f86950379074e0df80190baa085c6aa87b105562d84b2b89d5060a074c7718d271ace2fac2458a130af1074e3ac8afb0baa1ddca1a822905ea074c2bb8494845352bc5374217830a2d8200ccb61003206160b78d54803335ac2ea8d6716c21a640df8d39132233042e38d551a4e27c400c83d107c613c427f822d2bea322435a81852fc6607a0dfc90f184d06f61e883dd0f9e35aa050c1710142121c0de83d917aa085c7bc960707fe06fa10bc1bd07b22fbc5ea83a70b4600142b983d10142085c20a41bd8452091c0de86bf0dce30820dec229048e09240518487014205c451d8a37185a0b8c17286cb056e0ec442c88710c7a2d9c44781bd095665743964229890e05c42de80a117de14f45ea421784961afc2438171074e181433a8807057a168a0fecc8310522d6a0fac929126e09d49c641eb95f6138402040ad9e621ac40568497005203c4148948f05aa10cc26441e58522523c46d98230da613ba073c1650bee039a0bbc3fd091605dc15f81bf8e361c3c38a871d3081067e36d8370831f17fc02040c385f20934c7c401b831e05f40f2801b10ca0fcc132819e8037063c0be81e50036037c0df85c106761b4c5b6840d018506fe06f801b031e0794003817d0042067c3da81be833f21942e383f32325063e00d80df031e07ac0108529033e170419d8949067a5e4c2ae9808833f037c00d87b9031e07ac0cf80138a52004c49f41eb831e006c06f81eb0b8e24fc0cf41eb831e006c06f8119000d067e0cf8d44831f006c3dc80df04a20d346a2818f091a067e5bf8d8b0cb634ca0c7c01b0f72037c128834d0bb90456ab196a30005006e06f8d45192a006c08a8d85031e1a5c2a18d8b02460f8ca2c947516da24ac20f816f13e220940cd8d330376090c442418f9a8a325400d811503d60f4494e82510b8e0774c6541158036063c06f9771022a361200dcc9517ea0f7c00d8c9503d6351200dc18f01be5dc400d83e5060a3de41fc9234831f361406f849f1a8a325400d818f0d2e150c6198d8b149a36245248b7f0d7e048c31f8c1503d610a42b28fbd05d60ba42f189f13075063e00d8c9501be2d246c28d89007a18fc13b8bf4803732546a280df0036063c0cf81f50cae54ec952968f07a2142c26881ea83eb006c0c78c951a8a037cbb892a507a207ae6b6812315062db20cfc0df00361ac40c7826304ae1ed436c80f3092e1b6412b8405042e5f6209ed5c50efa5f3c341932330ae537c142813c831f07ac666401b992a07ac6a2854301be063c6848d0b0d2e0cbc0cf86b51f0e048ca2c947500362d54541892b083e122c681882519ba146c13e419f9a162f7c71386350c6e300a0c7cc951a8a210c06f81f51b161a7c0c7987d0a8607f4091945907c6) (q (ReplayFast.packedGroup 6 0x2da43a485c116be2d8cab98b6728d625240028b37007e4c145ac403f8f6a00fa052c0470f4d02165ad874f0ba617445af8b5916ba2f2425188c7118a4da446f88a91256154c2ab858502621db45b1869f0c2218544468635066e04d43cf400dafd25fec0e7803b03960a4c0068035010a06dc07b97fb03ee01143538f411a35021601a800d039603dcbfd803b2fd210bc3848a691356197201ad3ed03965fec01d8293045a5fa40e78035036e494201ac0cb002203a402b80f701a2073c06f8103036e021401a822b15420fe44d9826124d20ad417880a510aa4f74060822b22564a240a5850110b5040e0db90b081bf004402b90311f823f640a580370456073c0db85f7154240d41fc89b308ce098481382b510b501a6bfd81cb01ee00ec14981cf036e01a40fb85f7037a10dc02281ae80d3073c2e881b72ff600ec149822d27da01a414d817c80d35444114404b808a346a006c1cf045a1dcc00687590bee1e8a006d3ed039e06dc0e7822d2ff600ec149822f001a1684ae08aa105c205f2006c22f039603dc07481cf2ff608b4bf487a726b6012c21780230c9e2e84006404b845a5fa40818773045e00ecbd6820103965fec149815f039e2f1c0be883f1b7e03dc3d3816b0f0203a406885e300d24a3c14f89b32c9a0e0ca9384550ab6012c06f4069837601a206fc30f117e054c0a690fe80d30fe40348581254a037c0d2923282bf03dc01d97fb02be5eb41008a9d07f205d2117d7fb00760a4c065422d80aa5fec01d829327da032a114c3f316e231ba065c1cf036e311202ac1cf00760e940e580f70ee65fec14994ad00aa4d6c06581d7836e10cc26981d68197010c3cd80ca843f10c40ebcaf9035f6354687405580765fec1498054830b37cc00841758b02009202ad4ad00a9057e242935b08650426731837681bf2f644158e11193e2fec21f8d0e81bb31dc6328c3d18be503463c40cb82fa301c16740a581ba0ad442b80a48127011468781832d4663540b2808315f2134c0c1803b2fd208140088c7f02463f64879826b17c1020eaac97350d6229d2039cf590b1e56c2035c0df1b6101a6aac97fb07f21604637882b26b610c2006c5f30046008402386650f4e18d432787730f4600140348d0f1a6e00341149369125605d464140698042011c2f987730f4600143328115107e6352023c08302c6075c01180470a461b4497f807901ea03a438483290c9e1e643c9973f036e024c9bf841926b60d9c127831d019601ac0d78b2c808f06dc041807303ae008401185e302be14c407a80ef0e12011c1b384cb180e3112023c0f50e121e643c992b90c9e575407480ef03ae093c0238185021201a20c2ceef034218bc80484d7187e30d42158c42808f024c07480ef01ea03443c080cb021260640c28047230904260b189bb180e04220c2c21f056642b48539045030a41620afd2ff0107020c113407380e6089c298852f060659ca039c15f03ae59cc0c683a1054201ca041c5310a5e0972035c66503ae008418a8347257201ac33f8339311e3be40414229a5ba0a22113c0410c05088602685d8843700f41f7404d8d5a0132109c5350cca17145ed811907dd07466ae89ff1a4906d635788f70682178203bc077036a36ca056c33b2f2602b20dac07703062b6c10940778d621f4c56d87cd0e46060c3da83bb078206d416099632ebe5fc419e807900ee01d4b5786a7045216c42b6970b26b610ccc0482dc836b060c14040a78306018c69b853b32d901160c187b5093e06d435987d332c20fac11081d105820a4414b804504365cdc07797fb305e506c0e5843702ae34dc29d9067231246048cf90cf231a46a489b80d708c6029a10dc21b23ed01160da86b30fa6074414b82910f6a060c160822104366584130849f044e438c83c91c3183646d40908123008a035c11281f923be62bcc5282298c06001a0fcc42b084a07e2113c1d10442127cbfd941b31ad074624f81b50d661f4c1f581d1306a10d411098bd09d62be20e8c221093e07444864221893e060cb5182208437127c0c181bb04360886b4793ed025a01d450b421b836a1acc3e983eb02fa63420dac49f030606d40dd821b036a06ecc5e81b5037636cc0c1968e81c706d40dd849f0306038c10dd7d1042712d474a40e3836a06ecc5e81b5038206ec0c180e303a62fac6448d6303b31fdc69c41d38306558c30140e3836a060c96a968f025a038c0dd883483a3073cbfd84370bf22be20dad1f703a2028c24f97fb086e06d20e8c49f09b647da0ded3ed030764441f4817d044646ba07dc7d7196e344c6878b57030650dc38c80fa836b2fb4a148be482130d940844145819a1b4415440c78362031c75a413f800a04fa053c145014d02463db809083632e5467b41a181b63a2a0c7c5d101f1062e3eb8372803b1cdc00e41798cde16f20b0c1b70b8d05063da888a826f076419841338bf6063a094c24105fe0c3204ac691012904965ed8890817f028c05f410fa2560ccc92840ffa91e13ba06dc0db01fe0b043dc822281ff036c77b82c081b7311480d8db2816b1dc402187a280b71cc419c4047a01a062c87a403b80ee4252012c02503a6036c8e940258076009402381d325f50096012801f2e9e011e01d9261004a07448ac8f7f008e157c92c80b500b6009488397510d92084a05ac1d3004a) (ReplayFast.packedGroup 6 0x344a0d3c21b269906360228d1c8317518449841858142331a0bfd35d02fd028e0518123136a005a0bccd57303a34a200dc01b1aed04f600b87b50a8624c4c6f9369127253e49d18b4902f2310413795331a5a35e41fd813c82f333243d48d7a82eb5cd4767808281a3199429a86ab0bc6073c0be875920e617140688043011219141cf830082d3005c0e08d54825f07cc43f88612a020cfc321812e82cf50d406d415f82de50b4b4a400f801e089a0acd4190fa10556bfd803b0cbd054e9a685c11a82065c1f784a300ee232c0dd985881ef15cc07b414d8306167a0a5d52700f654920a0c31b147d04d6ae688390c35009eb9a802703fd04c60b3879d18b504262b5836880fb1b8cbca4059893e0162032d4ef1c39011e33287590ee617bc02387a280c330cc9be8c2b31da54cc3ee88d5185a30bc3b48c1f2366308a001c06500fa000c0308a692ca21ee411388b516e604242e440eda17a069c822407d80060c6c0328a69079a1c2400287b92e3e0d740e6973a80c30194001831b0e121ee4a7487910f3a11e2001c07d01da0c6c03287b900060f341338061031a0d6a001c07d01da04c4b288065000a5c7c00196bb147a176a098c31b000a1ee43b880cf051e0ea413440ed80fa0c6c09a800501da5c7c1e68a7305923a6a076c06501da2dcc11388b481db019411396510b8d01f6b24831b06c201f41e6825705a6221a03ec31b06c201f4030931a80fb594403287b9078a01f411394e906fa17741a685ca80fb01f43dc80050636073203ec31b06ba00143dc8c0706390196032964900f902f63dc84e501da0d7c0a2407d8bb6148c2f040658636001414180650a4a14c42ee4065863601f43dc877f087a0a8403285210bb901f600282c900ea01f418d80050f724c6c1e6814b028204c43bf80bd12f6078456782d5281e4c420a0c31b00fa01d40a0814ba6360db40aa897a828304c47284135847e096a098c39707320192092c2c11e39040e0db818281ef0fd4012403980723c72047c08f02d103ceae68e9481d3081455440df94de001a06cc2cb2f99032e190817c802f005c5af40c18ee60dba00bc05d16d6005c5ab8b5b2c82005c5ab92dd16b502360b1822c80bb01745b0801716ae02160db804480bb178c00b8b5700b317140224017802e00fc5ad805900ba02140608b5b007e005c02c805d010a2d7c2519369125602345b5985f01bd02365ad8b5f007e128c463848b002e016402e80850f62595c4258b1d165606e45b1408596be17745b68543010a2daca3f876716ca4c8c36b91b306e22d9c1828184810b2db43ac80850ece2d941648140810b1ac4131812516ce2cac5b68837271a23fc49993630b7205acab38b1d148218d4a828e6c80bb01645ad8b5f0a8600fc5b08017093e252c4a38b6907221d2402e8b6d0ec217a412988370fe224443338c5d273d01765b48b610196037a02ccb5b16be00fc5b0801716ba01645b3805d16d21c445ac95170bb501765b385db0c8e2d642498b6116be2d742c385430db6067c58e869d00ba2dac3a7985f0b1661ec49388a930fd01763dc86b111ba044c1dc80f280b32d6c01f8b5d16be005c02c85d90d5a098c0928b6b0e9e5214b248b6c80b300fc5ad801716d201645ac85db0da2545202ccb5d0eca2d845af8587094625ac462936916ca24e44ff8b6d0eea598200bcb5b007e2d0c02e8017010a02345b5874f16ba2d9c3db86ad16c22d7c7d088b111a2244c96184ff092252ec2ec863505fa016421c8b69259e59543b58b64811b2d745b387b701a22da43bc82212cc22d7c462808c81a31edc4dc8220810b01745b3801716862d6c0428b5f0baa2d6425188cb27661ddc45e83fb031e20f43de8535166e0fb458e408596be2dac00b8b5b1d22396c2ea892131762d6200bc05d16ce00fc5b08b5b16da021400b8b6b16be150ca3f8fa129361d9c4998b6916ca0bcc73b818a802f2db45b0849f16be150c5b38b430446005c2dc818b26d224e49d18b6513724c8c0d58b68810b00fc2ed405d80ba2db435d808516be2d745b6822309bd021602e803f16b62d7c5b686bb16862d842a180d116d6088c52282070b720fec0c588ef26d200f449c8b1d27461a7404240d18d761a640fa996528fe23bc1fd818b0ece021606c8b6480bb00fc5ad808500ba2dacc2f8921270e2d7c2a193db018101765ad803f010a2d7c5b0805d16d2032e96580c18baa2d6202ecb5b007e02141118b5f0eee2d0c3ac88dd0baa01741e88b5902b22cdc0bc86bd0916231cbd1990d163902165b08b5d010a03045af8b43011a2314454887d2f462cda060c08516c22d742c380c916862c740e783d9044605f48d491910bb21f2400a83ef0c8a28f428f8519060502165ae8b6b30be24849c38b5f04465a5201fcb5b007e2dac3a780c116da032c5ac81b70ba202145af8b5d083e128c46288cb26d222a4413892b01a22d0c4c48b1d01d21f1c5b340e980421b3cc9b996f16d2027414894e11d22088c0be8b17033903460608b6d01a2037eb248b6681a3032c5ac803f16d62d6c6b78b5e819703042e98b6c81832d6c01f8b6b0e9e2d7ca428b5d01822ecc6208b6700422da201fcb5b2ee22da43a4803f16da51ac5af80050ba62cdc5ac848b0ba204c4161403faee22da45ad803f16be3104060c5cf16b100febb8813116b6)))) (q (q (ReplayFast.packedGroup 6 0x1ac04180130b8a01640e7803d23b1020e035806300e6103412680130b8a1acc3e9806d2e621b7c1ba97c704220a2c27a82da80d7018c03997a300d501de3ac8771019d01ce128825880d71ed4036835500d501b600985dc80d7016400981cf06e6088c05440638d6605f4bd695ad02f60fac04582a5054e08e44d4405da5a603f202cc01300562c2a025c15b034d00f60158017192a100463d402f934a50d47b4402b8656004c0158006805b1d643da80c08057004c0179657005a199401581190b8900be016853507a226e4009832b002e00ac0178d6d1aca33043b383113102084c693402f865600b429a83ef07a2005c0178cbb0b6632fa017c32b002e0704015803d0f6a0c440b694b32d4221cc08e8825033a0274025840d0da6030c17c80d3005d012e00981cf02fa267201ec7b507f607ec1b9402d805a005c05b88b3009500b60098759005a3d8ca00803d1ac62fac0ec8d14808b004c537403d805a3d8c009832b039e1d643da8445007a048c5f283df004900f600b81c121cd00b619587590f6a111400981cf002e00b40e090e70246004c03682232a3100b60158759005a1dc4021879f0c6a004c00b8d631a7201646aa8d1502de5394463803d11be54045f5402d8026176c015c02d0eda1ed41958759008a12a457d80130446005c0be805d03824304091802b022614142ea8c211976348c031886c80570114195822302fa00b43b687b50eb212a457d801700ba070486081231a6e0fec022832b044605f4016876d0f6a1d642548afb002e01740e090c1024601ac2ea8cbb1a46018c18883af276e00aa035c3fb008a0cac111817d005a1db43da875909522bec00b805d038243040918cbb07aa0c442df8d3480bb0114016832b0026330400c8d491aaa3214188811307f62a8a022d6490026005c022805d1b02359c6ad965717de0f7c2d9809a80bb004c022805d1ad200641eb405d80260cac003884b2cae01740358e030baa0f5a035d6571096054202ec013039e005c022850900ba35740e0965710960c146128b87017646fcbd4906c80bb122c28485eb002d011e009813a808b1e04016c32b0037001c009c01300361b3c19d81b7008a344c00d8013036e040c3678a01324252bc19d85d1008a344435598dd014e19940488db32d4617dc80480e10b1215445be816f219d006e0238d5b0026243c016806b00260174bd1817d0036011c2e880c900e6180c006981530ae3d02039c5f92f5203cc78e8b5e80d7017401697a302fa011c69b8189190e048c11190d2805b0174081802c80bb004c023848d121e0822023c1b7008e006c009805d02fa029c8d785d102de05c42bf80c931b22d1a02ec183008e006c246805d00ee0034bf598570bf23d0202ec047014e004c022801b0ba20324688928f0b12347200dc013003605cc0a64047836e011cbb8804a808f011c0db804a808f1704023996d0b82029cc97934d074e2b6c03b96a300762fbc12a80e91ae1011e0b78016805b0fbc2d18024803707ac009c05d0b82029c03980130a8601749a683d10036011c0818017031605bc49888cb26d2209c49c826f00d6048c63d8c8f07d600b2035d34d07a217040358047219e066c0be81bb00ed01ce02e85c100d6011c08181972255018e0318c8307aa32ea02ec01b0206004c02e806303fa32ea02ec01300360174023813d036e6482035c06b02060624b5181d280bb0f440238103002601cc1f5809b00ba4b740418bed0146322a041c8c51152231c44784870856153c0ed8bd680bb150c09b8d1d18fe2f8468b812303e6017449888c7118a237c454886114465402039c3d10036004c0418073196d020e00981030036020c2a1808518f6330c2158223043a6042042c013003601ce1118072810732ec0b8807380e6017200dc1030036004a035c1030026006c009806b0266011c081848d0106005c0b7808517e206341ef851b02a634ba042c01300d6040c246809b008e04f462085290a462b9a041c01300d6026c09980450206150c0238c91002e24c49b4893904de323c2948c7e80d704cc009817d3006005a023c04702065dc43c0801300d6021400b816f18fe343c5028a091a2e346c3aa83df024607cc1c488c7118a232c4248827013e04bc0cd406b82065dc4009808500d62f8468d848d1ec61aec1e880fa80e7230c9db8388805b1ed49a685c1067a02b44a440138026038c01681ab325e4d342e081ae802700b40dc80130bfa01cc04184d30125004e0718d5d1ac2005c01681b90026355c65f97fb017e344c35885c102ea126a05fcbe91a6e16ac3fb8c8680271d8405f83fb005a1ed46ab8be916de092495d8871276624ec1c981071ab634940098d3712ce344a05fc1bb01c600b405f80e3005a06e46b0801717d2357465f8401037a64bc11188591a2506f65f48d57190e521c1e98eb11ab618d49f98708817f28a45f48d5d2ff600ecbeb982f001a01d40ab86f12cc60e04a35865d2a7656bc05f8d1281c706dc0c18d372ee200b40de80e31a2506f6c9f8b3a834f1dcc23a402d9a6e12340be97a3037206ac9a685c1034e25245bb833b052260243849705005a04b40de41ab836e06aa0dec40d190e088c1b98123218906e609981b9091a069c29481aa837304cc0d585f90266060c459934d035f01dc1f741a78306356c0d381ab808a) (q (ReplayFast.packedGroup 6 0x1de42e9803f0f6e05f4205844b02ae001403440418ef24ed42e897d706420564a88403f807e555c0204057813e50d41e7403d807a023a01bc0430053024c0124011988a3a5407780af00525c9c02b8d9b2ab20a5c7988011235e44ac858921901ae089405480a7006e4a3c080843531a900de74a912b1b363114aac8297243202a47988011044a5c9c85880d7006e03bc057802900ae0984c1f9277015a11ec0f4847f25123ce4949860f1c0e36b409081f8815b3a540738d9a814f115c218927708c6118405340a986560cd40469250814f4a24075928e8147573462240a1810a054204fc257292500260048134813b002406e409b80122dc204bc0092785024e0048580812300246ba408b80123a92044c0091631021e0048086810b00249d7408380120fd2040c00917e501e60048d1e80ef0024618407380123032038c0090b8d01b60048d7c80d7002463c406780123542031c0091b1501760048d8280b700241f9405986b20bdc67b405380121732028c00902c101361b697251c11011e0048572808b573441a404380120fe200dd079008605f400d830b00a2064c0ca9045159e3efa00dd5cd0035010e83c883520ce5734604403fa80a555c3014035864210141c2401b90320ef2005c0090ba2173c10185e30016005c00d803d0bf217dc01a8043103200fa021c009006a009401e976902fa26fc0b5855b22ca4a3c60c90b1251206cc1e28467007e2b3cb9b9339021e44ac4bd804329ca63549b4842112721adc3ef8b7e8087051c2cc93d9157d00fea378aa0806b00240be803d007e00040ab8034807f52bcbb48c18807b008c01294af007a3164c5e81e7134900f6ad388191349008e1e88022805700246af401b8012006c6af40238ea22b3c3a6401b8036002c0b585d10b9e358469b81d112664d8c3fa949702f1006e0048017001605f42e885cf0406008c2d08d370e9e07b44909295003653a4b4798cb194d006e9d18d2511aa247c0f8400b801200ac00d820301b642c48b2800b0012156c0158203003645948d7810501b642c42f191f701aa4f940a181c8801746bc0828faf0ab6178c2fc85f725124a3c23380712d32207c00592810af600c4c6a803f2e6500c60048115005b57cc002810c8057002400d8203003b036c427401b8012080c07981572b9a4bbc622401381ee002601580090036007400985c52fa900ae00d800907d20014a0040098012004c0e7400982fa0024015801b000a1f3ca0080e5157900ae00980150056002401888c08057002400980150036131c00e802b0cb2006c00287b500b50026008802d008a00ac00983f11ace002431e917a801300ac0098d671ab6331c00e8bef07b2092451b8a3b07e23dec9ca8009185a061401e82e3098634fc51c917f20d2469c8d081c5056a118452c949e801328e400e802b00262fbc1ec8a371476359c155917f234e191401281c5002a00243c08043236204c4420918e808b088c016801d1ef6004c022804702d245fa023c013002e00743da94bd17d60f640238019116a032478e876d02ed01160098017013a330465f8e8110f645ec65b84c3197645cca729855119615440cc403d8056007460b80a118ad00b6009801d005a005c0e08beb0446006c4608abd06a2110a016c22322fd006e0098007005a004c01e801b1b6900f601e817d00560074009800710960c1402283d10776044c00c809b00220c9c60b85b33249011601e97b702f900f600980070eb21ed42ed8771068a55440bd85dd02fa006c0e7805901be0eec1df80b50086082c9818427008a025c2768aef134a38ca00dc013039e016400e801b0b460fbc0be822322dd006e009801b007a176c2038112807b006c00e84b50026073c02c8771007a0fbc021809b008a65842e284c332bd011600e801307de026c3ac81cf00b21ac43e592b9169900f6022801a80631d64015801d0f6a1964c0580f102521ac4a0081e50f4e0224018402b80561e0401e402b80260134355802b000a00543e7404d8f6a0074029804d0d9e03fc57d802b0eda04fc29a8413000a1aac3e2844d1181014e01585350026014a026c02b002601342ee405380a653a2026c04d00ea01e429a83e902fa004c0e786ab0f6a1b447dc82fb06fe10341b98186809b26e429a8665000a1aac00987b500da3dac18180b5009a171201ec01301f100ae0158c91003a004c29a83ef2c92084c2ee4031803a004c02e401d8062007400985da8063004c00e85d900c6595cbd1817d0f6a1d642cf876d09523d8c36d8013003a1714a5d84fd15f6230200ec01d0196007439595132f460074395873300ce004c0e788c1003a5e8c395873300ce00c435987cd07d6088c2ea80130032073c01e812b0c8a010c003403d80260064068818e80630fac0098031052217740188f2b0026073c01e92a906e63af2018c013039e01b401e899d00620dca033c7b506dd00f62068031ae620c8c1928080803b5e8c009800700265e8c01e806b2cae167c2a585c50aea00c436a801d0d8a019a018d7a3007a004cb2b85d50eee1ed43ac836f0d6602247b1804300d6073c2ba857700e6152c2a48031046a167c2e2817d11820a4415688b680e708d40be80590026073c03c865308fa243cbca80cd1e3a31c4719403d807a152c031806b8f6a01da031d7a3003500f6bd1806300e6) (ReplayFast.packedGroup 6 0x5eb43dc820f0a36221427d95d3159e206400c97910865006600b977f2bd203b404d80550f4d004602d81b707f6006414a8063002206c2031c05b078a0eec0ee401980b60f141dd96e711ea08e402d800700c206dc1fd801103624c0cb2e812706c6089c00c87a68023004402d406180b60f141dd87b9000a04340668061012602bc122406180b60eec01240358ee60e1c01a814880b3001c0be81b7235d00b607981251b6500162e880b50f6e0a743bc890f036e00142fc802d00b24ce4030402d8f6e02d414e8779036e0014016805a80c317e40be8059266203f4041804718dd016602d83191c3a0d74041875d01c900160be806100b600142fa80b9121a0164041809701c90186301809f015a03746d9405d80ba457c8cf81ad214501762378551217a41140d690ce80af016c00380368057055c0e580ef283217cc051402383822c4a003c00700020432003c00700ae1014000802304a21ee42e781b700ba00ac35a851b110a4c240308f41020e032c03e85b1044d018608180d100fe089a015c3fb002e018c015806080c735846a98d8900c65034690402b8d7e53e449987f50322019c0158e3d00f10046006815d00ea0044ad783bb1541017612887b9015e039c02e8007015202dcbfd80d9019a030c232815d0bee12640eb405d84a21ee4057840f000e02a405b81b70b9e005c039822708fe16c40ad8862800f008c00340578046001c02b85cf00d20c8412883cf0f7206dc02e806b802e26941609551021662f202ec05700ba0aac1908251079e008c3dc92d50222549c40c80992aa2031c06580e680d301741558023305e00ec00681572fae0e0202bc023002e017402b8403014e001a02bc32100ba0aac02b8001002e008c034806b00da24640058d6c80db34cc05d907a80d71dfcc17800d02720e12034c00100c6008c000832104a20f3c02e82ab00ae36246a980171a6602ec3b28c950f5a5a3c6a28123298e16242a08e870161017602e806900ee0174034801704fe3092034c01700d209fc011826d0f52094495783d104e61fb405580be80d31ea400087b90056005c086835500da01e40bf93a280bb09449578015001600040868d6106420f3c0b583d1002e008c3dc809d00ba0d54031826d0d3236940af8d1080bb01ac63b8c5f00d2017204ec251255e00540058001021a1ee405580cd017e0272055c32104a20f3caa897ad0f7202bc055840f0d0a02bc3dc82c10046094497181df054657a406a40ab84a21ee407380cf00ad008e1f3802301564cc4bf4815d12f502ae011803b039e5fec0db85f9015602bc08040ab80765fec0558f40804701441f380250046607a05ec0af0f7203fc05e80f681db393c0898b2f032603b2089d2351c8a1bac4ed410f82ae003204dc1650019016e02d809b004904362ee800b0bc102068fb9165035249a2017c081005d00663718018807f00fc01740a18dc60282083c6e330290416371820882071b8c0aa4101978200ba001c003005d0296052802e817b02f401740d981b200ba07fc145005d03f60da802e81f71b8c1194021804200ba07cc329005d03de527802e812b025401740ebb31a00ba074ca69005d039e260802e81cb5f3401740e38dc65322070c64d005d037e371830681bb0e2c01740d793e600ba06ad947005d034e4a0802e81a31b8c95140cf86a600ba066c34d005d032e371953c810b1b8c04240c3a22600ba060c8f7005d02fe9df802e816f1b4401740b58d9e00ba057c6af005d02b6294802e81571b8c33040a98a4600ba04fc531005d01ce380802e80df1c2401740698e961d14039406180ee2a14030405d8d32057a000c05d080e000202ec29d002a5eda02ac16300a900be69f801700ba00bc66398f11ab500be02e802f00d22fbcaa08d5a80d301bc1f38278805f01a431e85e3039e323c09180b7005d01be02e8d5b00de34b44cc8d7080df356c02e8fa1126653e46c294ab1a36067caa08bee80d301a40378d8500ba66046ad406f9ab6359c14e801700d2359c00783fb00ba02ac9b4892b198e1d3c1ee806e80d301a46a6406fa9ba24b2034c00b1acd00be871968f25aa1f8200cc47d325a139c27694cc800300043b6800f3201000600b800100321db428287e90db600bcaab817d08150066000817d001e01c42b882170032073c1ac40198f6e023c02d80018eda1fa436d86870cee14143e2800f00d215c40008577255e0c84a8881cf0086053c00c97d7103201bc5b995c7054501a63b68505276a5f5c04f80692a21027e3b687e90d0e4aba047c0050ee65824a7481090939020611b800280972cd40d18532808b020c1a58042808302045f08be9296e2fb201fc5590e11006e03881cf0f72001406d87e1008a006c4b08aa5002a0db400085db009628f201ec6e303dd003e48798fd002e00f401f93b50ba2174c04781b71c3e3184721843b0176003caab8041013d003e0548299001d02a685491e911c650d47ad408f807a00fc2e98dd4807b17442e981b7011e05bc0b38c19235e506401e408f836e00fc9da85d10ba62cc45e28b891746059c93490b10572023a053c1b724d1027e67d8bb118c237541fe80bb213d023e1c7995680df08c41ce8200807f00fc00b4069877e1f4201fc5d10192174c01f8069011e26940be85d110721de49da814b00dd01a62e880c90082))) (q (ReplayFast.packedGroup 5 0x3c00e40218002005c01e80a101f60834082400f80760004071897d001d00760db8011137e089c036806a8013001cbd681b70016004400080170042008c0218009003a554408580652666020200ec00100165eb4003829d021a00440db80210046002400e80e126b600ac01d97fb0bee00b407580f900de1df431485ec805b5fec07a96ff043d00ae4df806a80470c8400092a5078e56b4074810b046e0122010c001000e0a74008800b036e043400e80e12f5a05ac1dd840500c200bc01f803300810026a93800900f607fa00ec0b726b626fc7bd97d12f0e206490780cd01a603541e28095029217b2007c1031e81001e0098001801e00d4010800f000e05f400e97b30bee53a40004021801e001c00e80110031001e003805b04a2073c00e81dd00a21d32003c00f137e007401084e3000d00860be800f803a0084011800f039e019a007c01d005654fc010805b0ef2008c00581b7001e013401c8d9b0bf200c2015c01d301a008420683730446466a011c7b90f6e0dcc20682231dd9008600b80210046073c038802a804706dc7d7402180420d5400e953b00b6005c2718055002e073c029802a8043243c086401d802e008c0db8021003a00ae7d7802c803b008401181b70016005c015801c80ab071c02c4021804200d6003817c80470054010c0230042073c600803500b605f418c839b00e601a201ac02100460f6c20385da804301542fb94e9011a5dbc3b9805f09ee043c02d832112de0eec08d80230f4e00d41c3800d00ea0a742fc81b72ff600ec08684d5004250ec10a862501b60c5a010c08d00b617e42fb8261002e008405e80fd107e017404390091a6e0684777851302de3fb202ac05506420f9c01180770112018c1138c072b820a3408f407780aa06dc3dc8017077600b202ac0230ee6005c02d8319073653a42f7817d00aa01dc74a83512e4a22ac0f18f1c80ef10341b996092e4a2a92011c00b08a2017c00b81cf00e200b48fb968f1616008c89540738ee602e4a74406d82125702034c0911181019e0df80398072005a02ac5d10192001200fcf4100dd004603194af0bea00440be94e90bf2018c02a81dd078a0752008c5f9003e17e40db80250ea200443604063802e5e342fc80632b9a2692031c00f0016018c360851b0bc1018e2fc818080ab52bc00f4019818a06dcb8f8602802306dc2958a5f1d2e001cbaf400180b601841e183bb2f5a1ee400380010032004402d8007036e0eec1fd829f088e01ec11d823d024e06c404d87a6803306dc00580170d825cdc56795af058220640788c0701da0abc301400180b6001c0308001021a06dc1e283bb26b6) (q (ReplayFast.packedGroup 4 0x40128057008e4a94010800280130014000801501061ee4021800d0036005a003c009000a000400b80070086020c1a883490282002cb2683bb0035002e00380050029001eae6800680130c8418c805a800f001c00281cf002e01c43f040078002042c0be97ad12aa04b2002c007001251bc0038001000a26fc0058043001b022c047400b800e5eb40db8001001200ec002877302fa0a74190816b254a509c11b809b011a043c0499233070e086400580d7010a386408b8b8680171dcc1c386292532029441581a4801300143b98007000200240058c07008a0062004c011000f00140008017001606dc00385f90bea0034a74953b0086024cbd4800906b1003600080170106011c73c83591ef60026b92804a800f001c0db800b000a000411385a90012016c041825f09c500263b980010f720b641ac81c30085001e0db8005000217dca74804300b60034049832100ea057463783cd009e02ca002c001036e003c2fc8009000e05740e597e9003e001406f80130f520a740104005801e17e4004800702ba5fa4bfd803b000a043406080eb0efa19ec0184007800e003c01d81b70002311407792ff004e3872007c007036e3a540038017036e002cb9287e08013000401b4007800e0a740048021080a001c14e80090042015c08681b70022) (ReplayFast.packedGroup 0 0x240038003284e000401440038012000400197b70025000e0048005039e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37650 : (runProg 6 (evenMask 217) (s37650,get4 s37650 0) p37650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h78 h79 h91 h96 h106 h109 h111 h114 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37650 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,Z6791,(R u1 Z5 1)⟩,⟨(R Z914 u114 114),Z4416,Z7510,(R Z914 u114 114)⟩,⟨Z1569,(R Z5159 u114 114),Z1569,Z1569⟩,⟨Z2498,(R Z5770 u106 106),Z2498,Z2498⟩⟩,⟨⟨(R u68 Z174 68),Z3642,Z6957,(R u68 Z174 68)⟩,⟨Z1104,Z4550,(R (R (R Z7829 u46 46) u64 64) u128 128),Z1104⟩,⟨Z1871,(R (R Z5341 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u117 Z2742 117),Z6022,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3827,(R (R Z7127 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1224,Z4696,Z1224,Z1224⟩,⟨Z2031,(R Z5565 u109 109),Z2031,Z2031⟩,⟨(R Z2906 u128 128),Z6302,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4151 u106 106),(R Z7316 u46 46),(R (R Z650 u78 78) u109 109)⟩,⟨(R u91 Z1388 91),(R (R Z5002 u79 79) u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2235,(R (R Z5647 u32 32) u96 96),Z2235,Z2235⟩,⟨Z3052,Z6577,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3430,Z6848,(R u65 Z26 65)⟩,⟨(R u4 Z978 4),(R (R (R Z4440 u32 32) u96 96) u109 109),Z7586,(R u4 Z978 4)⟩,⟨Z1718,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1718,Z1718⟩,⟨Z2639,(R Z5793 u109 109),Z2639,Z2639⟩⟩,⟨⟨(R u14 Z243 14),Z3694,(R (R Z7008 u64 64) u128 128),(R u14 Z243 14)⟩,⟨Z1124,(R Z4582 u106 106),Z1124,Z1124⟩,⟨Z1925,(R Z5379 u106 106),Z1925,Z1925⟩,⟨(R u53 Z2759 53),Z6106,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u14 Z453 14),Z3873,(R (R Z7162 u64 64) u128 128),(R u14 Z453 14)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4913 u79 79) u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2062,(R (R Z5597 u32 32) u96 96),Z2062,Z2062⟩,⟨(R u57 Z2929 57),Z6362,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z706,(R Z4214 u106 106),(R (R Z7376 u64 64) u128 128),Z706⟩,⟨Z1435,(R (R Z5023 u79 79) u114 114),Z1435,Z1435⟩,⟨Z2274,(R Z5684 u109 109),Z2274,Z2274⟩,⟨(R Z3100 u128 128),(R (R Z6672 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3501,Z6886,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4461 u32 32) u96 96),(R (R Z7677 u64 64) u128 128),(R u68 Z1015 68)⟩,⟨Z1789,Z5259,Z1789,Z1789⟩,⟨Z2678,(R (R Z5827 u109 109) u114 114),Z2678,Z2678⟩⟩,⟨⟨Z304,Z3733,Z7053,Z304⟩,⟨Z1158,(R Z4622 u109 109),Z1158,Z1158⟩,⟨Z1966,(R (R Z5514 u32 32) u96 96),Z1966,Z1966⟩,⟨(R u53 Z2817 53),(R (R Z6168 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4058 u79 79),Z7193,(R u4 Z548 4)⟩,⟨Z1315,(R Z4951 u79 79),Z1315,Z1315⟩,⟨(R u57 Z2086 57),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2945 121),Z6425,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u14 Z762 14),(R (R Z4262 u32 32) u96 96),Z7429,(R u14 Z762 14)⟩,⟨Z1481,(R (R Z5044 u79 79) u114 114),Z1481,Z1481⟩,⟨Z2388,(R Z5715 u106 106),Z2388,Z2388⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6730 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3566,Z6923,(R u4 Z158 4)⟩,⟨Z1076,Z4494,(R (R Z7762 u64 64) u128 128),Z1076⟩,⟨(R u4 Z1831 4),(R Z5288 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2718 u114 114),Z5954,(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R u4 Z351 4),Z3782,Z7077,(R u4 Z351 4)⟩,⟨Z1182,Z4658,Z1182,Z1182⟩,⟨Z2004,(R (R Z5543 u106 106) u109 109),Z2004,Z2004⟩,⟨Z2857,Z6242,Z2857,Z2857⟩⟩,⟨⟨(R u68 Z587 68),(R Z4096 u79 79),(R (R Z7282 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1339,(R (R (R Z4984 u32 32) u79 79) u96 96),Z1339,Z1339⟩,⟨(R Z2210 u47 47),(R (R (R Z5631 u32 32) u96 96) u109 109),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3000 57),Z6509,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4308,(R (R Z7467 u64 64) u128 128),(R u65 Z840 65)⟩,⟨Z1518,(R (R Z5115 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u111 (R (R Z2453 u79 79) u109 109) 111),Z5737,(R u111 (R (R Z2453 u79 79) u109 109) 111),(R u111 (R (R Z2453 u79 79) u109 109) 111)⟩,⟨(R Z3237 u47 47),Z6764,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3373,Z6797,(R u1 Z13 1)⟩,⟨Z924,(R (R Z4423 u32 32) u96 96),(R (R Z7521 u64 64) u128 128),Z924⟩,⟨Z1594,Z5192,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5776 u106 106) u114 114),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3651,(R (R Z6970 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1110,(R (R Z4558 u106 106) u109 109),(R (R (R Z7839 u46 46) u64 64) u128 128),Z1110⟩,⟨(R u53 Z1881 53),(R (R Z5345 u32 32) u96 96),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2747 117),Z6030,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3833,Z7137,(R u65 Z415 65)⟩,⟨(R Z1232 u96 96),Z4714,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2038,Z5583,Z2038,Z2038⟩,⟨(R Z2910 u128 128),Z6318,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u14 Z655 14),Z4164,(R Z7339 u46 46),(R u14 Z655 14)⟩,⟨(R u91 Z1392 91),(R Z5008 u79 79),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2245,(R (R Z5651 u32 32) u96 96),Z2245,Z2245⟩,⟨(R Z3074 u64 64),Z6610,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,(R Z6859 u46 46),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R (R Z4444 u32 32) u96 96),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u4 Z986 4)⟩,⟨Z1726,(R (R (R Z5241 u32 32) u96 96) u114 114),Z1726,Z1726⟩,⟨Z2649,Z5810,Z2649,Z2649⟩⟩,⟨⟨Z264,Z3710,(R (R Z7021 u64 64) u128 128),Z264⟩,⟨Z1128,(R Z4590 u109 109),Z1128,Z1128⟩,⟨(R Z1946 u46 46),Z5402,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2763 53),Z6126,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3877,(R Z7168 u46 46),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1280 121),(R Z4920 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2070,(R (R (R Z5602 u32 32) u96 96) u114 114),Z2070,Z2070⟩,⟨(R u121 Z2933 121),Z6377,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z711,(R Z4222 u109 109),(R Z7388 u46 46),Z711⟩,⟨Z1450,(R Z5028 u79 79),Z1450,Z1450⟩,⟨Z2287,Z5692,Z2287,Z2287⟩,⟨(R Z3104 u128 128),(R (R Z6688 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3530,(R (R Z6900 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4465 u32 32) u96 96),(R (R Z7687 u64 64) u128 128),(R u53 Z1032 53)⟩,⟨Z1805,Z5265,Z1805,Z1805⟩,⟨Z2690,(R Z5831 u109 109),Z2690,Z2690⟩⟩,⟨⟨(R Z329 u79 79),Z3739,Z7061,(R Z329 u79 79)⟩,⟨Z1163,(R Z4630 u109 109),Z1163,Z1163⟩,⟨Z1971,(R (R Z5518 u32 32) u96 96),Z1971,Z1971⟩,⟨(R u53 Z2821 53),Z6186,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4070 u32 32) u79 79) u96 96),(R Z7198 u46 46),(R u4 Z557 4)⟩,⟨Z1326,(R (R Z4971 u79 79) u109 109),Z1326,Z1326⟩,⟨(R u121 Z2123 121),(R (R Z5618 u32 32) u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2949 57),(R (R Z6446 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z783 u32 32),(R Z4274 u106 106),(R (R Z7443 u64 64) u128 128),(R Z783 u32 32)⟩,⟨Z1496,(R Z5050 u79 79),Z1496,Z1496⟩,⟨(R (R Z2398 u78 78) u109 109),Z5720,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3203,Z6736,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3586,(R (R Z6931 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1087,Z4506,(R (R (R Z7793 u46 46) u64 64) u128 128),Z1087⟩,⟨(R u4 Z1837 4),(R Z5299 u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2725 53),Z5970,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3789,Z7083,(R u68 Z365 68)⟩,⟨Z1189,Z4672,Z1189,Z1189⟩,⟨Z2009,(R Z5550 u106 106),Z2009,Z2009⟩,⟨Z2871,Z6253,Z2871,Z2871⟩⟩,⟨⟨Z595,(R Z4113 u79 79),Z7293,Z595⟩,⟨(R u91 Z1370 91),(R (R (R Z4988 u32 32) u79 79) u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u111 Z2216 111),(R (R Z5635 u32 32) u96 96),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3011 57),(R (R Z6530 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z859,Z4312,(R (R Z7473 u64 64) u128 128),Z859⟩,⟨Z1533,(R (R (R Z5119 u32 32) u96 96) u109 109),Z1533,Z1533⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5750,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R Z3259 u128 128),Z6773,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3386,Z6821,(R u1 Z17 1)⟩,⟨(R u91 Z954 91),(R (R (R Z4429 u32 32) u96 96) u106 106),(R Z7542 u46 46),(R u91 Z954 91)⟩,⟨(R u65 Z1689 65),Z5224,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,(R Z5784 u106 106),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z212 65),Z3677,(R Z6978 u46 46),(R u65 Z212 65)⟩,⟨Z1116,(R (R Z4566 u106 106) u114 114),(R (R Z7848 u64 64) u128 128),Z1116⟩,⟨(R u53 Z1891 53),(R (R Z5349 u32 32) u96 96),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2751 117),Z6054,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3858,Z7147,(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z4726,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2052,(R (R Z5589 u32 32) u96 96),Z2052,Z2052⟩,⟨(R u57 Z2917 57),(R Z6334 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z663 14),Z4182,Z7357,(R u14 Z663 14)⟩,⟨(R Z1418 u27 27),(R (R (R Z5013 u79 79) u106 106) u109 109),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2256,Z5662,Z2256,Z2256⟩,⟨Z3086,(R Z6638 u46 46),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3469,(R (R Z6873 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4448 u32 32) u96 96) u114 114),(R (R Z7642 u64 64) u128 128),(R u68 Z999 68)⟩,⟨(R Z1760 u106 106),(R (R Z5245 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2661,Z5816,Z2661,Z2661⟩⟩,⟨⟨(R Z279 u78 78),Z3718,(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z279 u78 78)⟩,⟨Z1134,Z4604,Z1134,Z1134⟩,⟨Z1952,Z5414,Z1952,Z1952⟩,⟨(R u117 Z2787 117),Z6140,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z493,Z3881,Z7178,Z493⟩,⟨Z1299,(R Z4933 u79 79),Z1299,Z1299⟩,⟨Z2076,(R (R Z5606 u32 32) u96 96),Z2076,Z2076⟩,⟨(R u121 Z2937 121),Z6394,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z719,Z4237,(R (R Z7397 u64 64) u128 128),Z719⟩,⟨Z1471,(R (R Z5032 u79 79) u109 109),Z1471,Z1471⟩,⟨(R Z2292 u106 106),(R Z5697 u114 114),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6710 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3538,Z6907,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),Z4470,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u117 Z1058 117)⟩,⟨Z1815,(R Z5273 u106 106),Z1815,Z1815⟩,⟨Z2698,(R Z5842 u114 114),Z2698,Z2698⟩⟩,⟨⟨Z334,Z3759,Z7066,Z334⟩,⟨Z1167,(R Z4642 u109 109),Z1167,Z1167⟩,⟨Z1975,(R Z5524 u109 109),Z1975,Z1975⟩,⟨(R u117 Z2835 117),Z6210,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4076 u79 79),(R Z7244 u46 46),(R u4 Z564 4)⟩,⟨Z1331,(R Z4976 u79 79),Z1331,Z1331⟩,⟨Z2151,(R (R Z5623 u32 32) u96 96),Z2151,Z2151⟩,⟨(R u57 Z2953 57),Z6466,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4286,Z7451,(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1500,(R Z5055 u79 79),Z1500,Z1500⟩,⟨(R u111 Z2433 111),(R (R Z5726 u109 109) u114 114),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R Z3207 u128 128),Z6742,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3594,Z6937,(R u68 Z166 68)⟩,⟨Z1092,(R Z4515 u106 106),Z7806,Z1092⟩,⟨(R u68 Z1853 68),Z5308,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),Z5986,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3800,(R Z7091 u46 46),(R u68 Z372 68)⟩,⟨(R Z1203 u32 32),(R Z4679 u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2013,Z5556,Z2013,Z2013⟩,⟨(R Z2883 u64 64),Z6270,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4120 u79 79),Z7298,(R u14 Z609 14)⟩,⟨(R u91 Z1375 91),(R (R Z4992 u79 79) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u111 Z2222 111),(R (R (R Z5639 u32 32) u96 96) u114 114),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z3028 121),Z6546,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z879,Z4378,(R Z7479 u46 46),Z879⟩,⟨(R Z1548 u96 96),(R (R Z5124 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 Z2482 111),(R Z5757 u106 106),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3325,(R (R Z6778 u64 64) u128 128),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3422,(R (R Z6838 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z966,(R (R Z4434 u32 32) u96 96),(R (R (R Z7563 u46 46) u64 64) u128 128),Z966⟩,⟨(R u65 Z1700 65),Z5232,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R Z5788 u106 106),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z219 65),Z3686,(R Z6997 u46 46),(R u65 Z219 65)⟩,⟨Z1120,(R Z4574 u106 106),Z1120,Z1120⟩,⟨(R u117 Z1909 117),Z5362,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2755 53),(R Z6086 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3862,(R Z7154 u46 46),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4731,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2057,(R (R Z5593 u32 32) u96 96),Z2057,Z2057⟩,⟨(R u57 Z2922 57),(R (R Z6348 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),(R (R Z4202 u32 32) u96 96),(R Z7366 u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨(R u91 Z1423 91),(R (R Z5018 u79 79) u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2264,Z5675,Z2264,Z2264⟩,⟨Z3093,Z6654,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3491,(R (R (R Z6880 u46 46) u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4454 u32 32) u96 96),(R Z7663 u46 46),(R u68 Z1008 68)⟩,⟨Z1765,Z5254,Z1765,Z1765⟩,⟨Z2668,(R (R Z5823 u109 109) u114 114),Z2668,Z2668⟩⟩,⟨⟨Z291,Z3725,Z7042,Z291⟩,⟨Z1146,Z4610,Z1146,Z1146⟩,⟨Z1961,(R (R Z5510 u32 32) u96 96),Z1961,Z1961⟩,⟨(R u53 Z2807 53),Z6150,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u91 Z529 91),Z3885,(R (R Z7187 u64 64) u128 128),(R u91 Z529 91)⟩,⟨Z1310,(R Z4941 u79 79),Z1310,Z1310⟩,⟨Z2080,(R (R (R Z5610 u32 32) u96 96) u106 106),Z2080,Z2080⟩,⟨(R u121 Z2941 121),Z6406,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z731 u47 47),Z4243,(R (R Z7422 u64 64) u128 128),(R Z731 u47 47)⟩,⟨Z1475,(R Z5040 u79 79),Z1475,Z1475⟩,⟨(R (R Z2318 u46 46) u47 47),Z5704,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6717,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3547,(R Z6913 u46 46),(R u4 Z146 4)⟩,⟨(R u117 Z1065 117),(R Z4482 u109 109),(R (R Z7753 u64 64) u128 128),(R u117 Z1065 117)⟩,⟨(R u4 Z1822 4),Z5281,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2714 u114 114),(R Z5860 u114 114),(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u4 Z341 4),Z3775,Z7072,(R u4 Z341 4)⟩,⟨Z1177,(R Z4648 u109 109),Z1177,Z1177⟩,⟨(R Z1998 u47 47),Z5539,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2845 117),(R (R Z6230 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4086 u79 79),(R (R Z7256 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1335,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1335,Z1335⟩,⟨(R Z2162 u46 46),(R (R (R Z5627 u32 32) u96 96) u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2973 121),Z6486,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4294,(R Z7457 u46 46),(R u1 Z814 1)⟩,⟨(R u14 Z1508 14),Z5084,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u111 (R (R Z2449 u79 79) u109 109) 111),(R Z5730 u109 109),(R u111 (R (R Z2449 u79 79) u109 109) 111),(R u111 (R (R Z2449 u79 79) u109 109) 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z6747 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3620,(R Z6942 u46 46),(R u68 Z170 68)⟩,⟨Z1100,(R Z4530 u114 114),(R (R Z7817 u64 64) u128 128),Z1100⟩,⟨(R u68 Z1860 68),Z5312,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),Z6002,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3808,(R Z7114 u46 46),(R u68 Z379 68)⟩,⟨Z1212,(R Z4686 u114 114),Z1212,Z1212⟩,⟨(R u111 Z2021 111),(R (R Z5560 u109 109) u114 114),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2897,Z6286,Z2897,Z2897⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4140 u32 32) u96 96),Z7302,(R (R Z646 u78 78) u79 79)⟩,⟨(R u91 Z1381 91),(R (R Z4996 u79 79) u114 114),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2230,(R (R Z5643 u32 32) u96 96),Z2230,Z2230⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6562,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z890,Z4396,(R (R Z7488 u64 64) u128 128),Z890⟩,⟨(R (R Z1552 u78 78) u96 96),Z5147,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 Z2489 111),(R (R Z5763 u106 106) u109 109),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3337,Z6784,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3355,(R (R Z6792 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R Z915 u114 114),Z4418,(R (R Z7511 u64 64) u128 128),(R Z915 u114 114)⟩,⟨Z1573,(R (R Z5166 u109 109) u114 114),Z1573,Z1573⟩,⟨(R Z2506 u128 128),(R Z5772 u106 106),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z175,Z3644,(R (R Z6958 u64 64) u128 128),Z175⟩,⟨Z1105,Z4551,(R (R Z7832 u64 64) u128 128),Z1105⟩,⟨(R u53 Z1874 53),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2743 117),(R (R Z6026 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3828,Z7128,(R u1 Z395 1)⟩,⟨(R Z1229 u96 96),Z4702,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2032,Z5571,Z2032,Z2032⟩,⟨(R Z2907 u128 128),Z6306,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4154,(R (R Z7319 u64 64) u128 128),(R (R Z651 u79 79) u109 109)⟩,⟨(R u91 Z1389 91),(R (R Z5004 u79 79) u109 109),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2239,(R (R Z5648 u32 32) u96 96),Z2239,Z2239⟩,⟨Z3062,Z6578,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3451,(R Z6852 u46 46),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R (R Z4441 u32 32) u96 96),(R (R Z7596 u64 64) u128 128),(R u4 Z980 4)⟩,⟨Z1720,(R (R Z5238 u32 32) u96 96),Z1720,Z1720⟩,⟨Z2645,(R Z5795 u109 109),Z2645,Z2645⟩⟩,⟨⟨(R u14 Z248 14),Z3696,(R Z7012 u46 46),(R u14 Z248 14)⟩,⟨Z1125,(R Z4583 u106 106),Z1125,Z1125⟩,⟨Z1931,(R Z5381 u106 106),Z1931,Z1931⟩,⟨(R u53 Z2760 53),Z6110,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u14 Z459 14),Z3874,(R Z7163 u46 46),(R u14 Z459 14)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4914 u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2064,(R (R (R Z5598 u32 32) u96 96) u106 106),Z2064,Z2064⟩,⟨(R u121 Z2930 121),Z6364,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z707,(R Z4216 u106 106),(R Z7379 u46 46),Z707⟩,⟨Z1436,(R Z5025 u79 79),Z1436,Z1436⟩,⟨Z2276,(R Z5685 u109 109),Z2276,Z2276⟩,⟨(R Z3101 u128 128),(R Z6674 u46 46),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3503,Z6889,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4462 u32 32) u96 96),(R (R Z7681 u64 64) u128 128),(R u68 Z1016 68)⟩,⟨Z1790,(R Z5262 u114 114),Z1790,Z1790⟩,⟨Z2679,(R Z5828 u109 109),Z2679,Z2679⟩⟩,⟨⟨Z317,Z3735,Z7058,Z317⟩,⟨Z1160,(R Z4624 u109 109),Z1160,Z1160⟩,⟨Z1968,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1968,Z1968⟩,⟨(R u53 Z2818 53),Z6170,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4060 u79 79),Z7194,(R u4 Z551 4)⟩,⟨Z1317,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1317,Z1317⟩,⟨(R u57 Z2089 57),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2946,Z6426,Z2946,Z2946⟩⟩,⟨⟨Z765,(R (R Z4264 u32 32) u96 96),(R Z7430 u46 46),Z765⟩,⟨Z1485,(R (R Z5045 u79 79) u114 114),Z1485,Z1485⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5716 u106 106),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6732,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3581,Z6924,(R u68 Z159 68)⟩,⟨Z1077,Z4496,(R Z7764 u46 46),Z1077⟩,⟨(R u4 Z1833 4),(R Z5289 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2721 53),Z5958,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3784,(R Z7078 u46 46),(R u4 Z352 4)⟩,⟨Z1183,Z4660,Z1183,Z1183⟩,⟨(R u111 Z2005 111),(R Z5547 u106 106),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨Z2859,Z6245,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4098 u79 79) u114 114),(R Z7283 u46 46),(R u68 Z589 68)⟩,⟨Z1340,(R (R (R (R Z4985 u32 32) u79 79) u96 96) u114 114),Z1340,Z1340⟩,⟨(R Z2212 u47 47),(R (R (R Z5632 u32 32) u96 96) u114 114),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3001 57),Z6514,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4309,Z7468,(R u65 Z843 65)⟩,⟨(R u14 Z1519 14),(R (R Z5116 u32 32) u96 96),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2454,Z5746,Z2454,Z2454⟩,⟨(R u111 Z3254 111),Z6769,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3375,(R (R Z6805 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R Z938 u27 27),(R (R Z4425 u32 32) u96 96),(R Z7527 u46 46),(R Z938 u27 27)⟩,⟨(R u91 Z1597 91),(R (R Z5195 u32 32) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5778 u106 106) u114 114),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3671,Z6973,(R u65 Z206 65)⟩,⟨Z1113,(R (R Z4560 u106 106) u109 109),(R (R Z7842 u64 64) u128 128),Z1113⟩,⟨(R u53 Z1885 53),(R (R (R Z5346 u32 32) u96 96) u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2748 117),Z6034,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3837,(R Z7141 u46 46),(R u65 Z418 65)⟩,⟨(R Z1233 u96 96),Z4718,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2040,Z5586,Z2040,Z2040⟩,⟨(R Z2911 u128 128),Z6322,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4166 u114 114),(R (R Z7342 u64 64) u128 128),(R u14 Z657 14)⟩,⟨(R u91 Z1393 91),(R Z5010 u79 79),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2246,(R (R Z5652 u32 32) u96 96),Z2246,Z2246⟩,⟨(R Z3075 u64 64),(R (R Z6626 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3462,(R (R Z6862 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R (R (R Z4445 u32 32) u96 96) u114 114),(R (R Z7632 u64 64) u128 128),(R u4 Z987 4)⟩,⟨Z1729,(R (R Z5242 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2658,Z5812,Z2658,Z2658⟩⟩,⟨⟨Z270,Z3713,(R (R Z7026 u64 64) u128 128),Z270⟩,⟨Z1129,Z4594,Z1129,Z1129⟩,⟨(R Z1948 u46 46),(R Z5405 u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2781 117),Z6130,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3878,(R (R (R Z7169 u46 46) u64 64) u128 128),(R Z490 u106 106)⟩,⟨Z1288,(R (R (R Z4924 u32 32) u79 79) u96 96),Z1288,Z1288⟩,⟨Z2071,(R (R Z5603 u32 32) u96 96),Z2071,Z2071⟩,⟨(R u121 Z2934 121),Z6378,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z713,Z4226,(R (R Z7391 u64 64) u128 128),Z713⟩,⟨Z1458,(R (R Z5029 u79 79) u109 109),Z1458,Z1458⟩,⟨(R Z2289 u106 106),(R Z5693 u114 114),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3105,(R Z6694 u46 46),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3531,Z6901,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4466 u32 32) u96 96),(R (R Z7696 u64 64) u128 128),(R u53 Z1038 53)⟩,⟨Z1808,Z5266,Z1808,Z1808⟩,⟨Z2691,(R Z5834 u109 109),Z2691,Z2691⟩⟩,⟨⟨Z330,Z3741,Z7062,Z330⟩,⟨Z1164,(R Z4632 u109 109),Z1164,Z1164⟩,⟨Z1972,(R (R Z5519 u32 32) u96 96),Z1972,Z1972⟩,⟨(R u53 Z2822 53),Z6194,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4071 u32 32) u79 79) u96 96),(R (R Z7201 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1327,(R Z4972 u79 79),Z1327,Z1327⟩,⟨(R u121 Z2125 121),(R (R (R Z5619 u32 32) u96 96) u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2950 57),(R (R Z6448 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4275 u106 106),Z7444,(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1497,(R Z5052 u79 79),Z1497,Z1497⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5721,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3204,Z6738,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3589,Z6932,(R u68 Z163 68)⟩,⟨Z1088,Z4510,(R (R Z7796 u64 64) u128 128),Z1088⟩,⟨(R u4 Z1838 4),(R Z5300 u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),Z5974,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3791,Z7085,(R u68 Z366 68)⟩,⟨Z1192,(R Z4674 u114 114),Z1192,Z1192⟩,⟨Z2010,(R Z5551 u109 109),Z2010,Z2010⟩,⟨Z2878,Z6254,Z2878,Z2878⟩⟩,⟨⟨Z599,(R Z4114 u79 79),Z7295,Z599⟩,⟨(R u91 Z1372 91),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2219,(R (R Z5636 u32 32) u96 96),Z2219,Z2219⟩,⟨(R u57 Z3013 57),(R (R Z6532 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z864,(R (R Z4370 u32 32) u96 96),Z7474,Z864⟩,⟨Z1535,(R (R Z5120 u32 32) u96 96),Z1535,Z1535⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5752,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3317,Z6774,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3390,Z6823,(R u1 Z18 1)⟩,⟨Z956,(R (R (R Z4430 u32 32) u96 96) u106 106),(R (R Z7551 u64 64) u128 128),Z956⟩,⟨(R u65 Z1692 65),Z5226,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,(R Z5785 u106 106),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z213 65),Z3682,(R (R Z6981 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1117,(R Z4570 u106 106),(R (R (R Z7851 u46 46) u64 64) u128 128),Z1117⟩,⟨(R u117 Z1900 117),(R (R Z5350 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2752 117),Z6074,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3859,(R Z7148 u46 46),(R u65 Z427 65)⟩,⟨(R u57 Z1253 57),Z4727,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2053,(R (R (R Z5590 u32 32) u96 96) u109 109),Z2053,Z2053⟩,⟨(R u57 Z2918 57),(R Z6336 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z664 14),Z4186,(R Z7358 u46 46),(R u14 Z664 14)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5014 u79 79) u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2258,(R Z5669 u106 106),Z2258,Z2258⟩,⟨Z3087,Z6646,Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z35,Z3471,(R Z6874 u46 46),Z35⟩,⟨(R u68 Z1002 68),(R (R Z4450 u32 32) u96 96),(R Z7648 u46 46),(R u68 Z1002 68)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5246 u32 32) u96 96),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2665,(R (R Z5817 u109 109) u114 114),Z2665,Z2665⟩⟩,⟨⟨(R Z280 u78 78),Z3719,(R (R Z7036 u64 64) u128 128),(R Z280 u78 78)⟩,⟨Z1135,Z4606,Z1135,Z1135⟩,⟨Z1954,Z5416,Z1954,Z1954⟩,⟨(R u117 Z2788 117),Z6142,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z514 u27 27),Z3882,Z7179,(R Z514 u27 27)⟩,⟨Z1300,(R Z4934 u79 79),Z1300,Z1300⟩,⟨Z2077,(R (R Z5607 u32 32) u96 96),Z2077,Z2077⟩,⟨(R u121 Z2938 121),(R (R Z6398 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z722,Z4238,Z7402,Z722⟩,⟨Z1472,(R (R Z5035 u79 79) u109 109),Z1472,Z1472⟩,⟨Z2293,Z5699,Z2293,Z2293⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6712 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3540,Z6908,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),Z4472,(R (R Z7740 u64 64) u128 128),(R u117 Z1059 117)⟩,⟨Z1816,(R Z5274 u106 106),Z1816,Z1816⟩,⟨Z2709,Z5843,Z2709,Z2709⟩⟩,⟨⟨(R u4 Z335 4),Z3761,(R (R Z7067 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1169,(R Z4644 u109 109),Z1169,Z1169⟩,⟨Z1976,Z5530,Z1976,Z1976⟩,⟨(R u117 Z2836 117),Z6214,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4080 u79 79),(R (R Z7247 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1332,(R Z4977 u79 79),Z1332,Z1332⟩,⟨(R Z2157 u46 46),(R (R Z5624 u32 32) u96 96),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2954 57),Z6470,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4290 u114 114),(R (R Z7452 u64 64) u128 128),(R (R Z809 u79 79) u96 96)⟩,⟨Z1505,(R Z5056 u79 79),Z1505,Z1505⟩,⟨(R u111 Z2435 111),(R Z5727 u109 109),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R Z3208 u128 128),Z6743,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3595,Z6938,(R u68 Z167 68)⟩,⟨Z1093,(R Z4516 u106 106),(R Z7808 u46 46),Z1093⟩,⟨(R u68 Z1854 68),Z5309,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),Z5990,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3801,(R (R Z7094 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R Z1207 u32 32),(R Z4680 u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u111 Z2014 111),Z5557,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2891,Z6274,Z2891,Z2891⟩⟩,⟨⟨Z612,Z4122,Z7299,Z612⟩,⟨(R u91 Z1377 91),(R Z4993 u79 79),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2224,(R (R (R Z5640 u32 32) u96 96) u114 114),Z2224,Z2224⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6550,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z882,(R Z4382 u106 106),(R (R Z7482 u64 64) u128 128),Z882⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5125 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 Z2484 111),(R Z5758 u106 106),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3327,Z6779,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3424,Z6839,(R u65 Z23 65)⟩,⟨Z970,(R (R (R Z4437 u32 32) u96 96) u109 109),Z7567,Z970⟩,⟨(R u65 Z1703 65),Z5233,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,(R (R Z5790 u109 109) u114 114),Z2634,Z2634⟩⟩,⟨⟨Z225,Z3689,(R (R Z7000 u64 64) u128 128),Z225⟩,⟨Z1121,(R Z4578 u106 106),Z1121,Z1121⟩,⟨(R u117 Z1913 117),(R (R Z5374 u106 106) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2756 53),(R (R Z6098 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z436,Z3863,(R (R Z7157 u64 64) u128 128),Z436⟩,⟨(R u121 Z1268 121),Z4732,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2058,(R (R Z5594 u32 32) u96 96),Z2058,Z2058⟩,⟨(R u57 Z2926 57),Z6350,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R (R Z4203 u32 32) u96 96),(R (R Z7369 u64 64) u128 128),(R (R u14 Z675 14) u46 46)⟩,⟨(R u91 Z1424 91),(R (R Z5019 u79 79) u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2266,Z5679,Z2266,Z2266⟩,⟨Z3094,(R Z6658 u46 46),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3495,(R (R Z6883 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4455 u32 32) u96 96),(R (R Z7666 u64 64) u128 128),(R u68 Z1010 68)⟩,⟨Z1782,Z5255,Z1782,Z1782⟩,⟨Z2671,(R (R Z5824 u109 109) u114 114),Z2671,Z2671⟩⟩,⟨⟨Z301,Z3726,Z7048,Z301⟩,⟨Z1151,Z4614,Z1151,Z1151⟩,⟨Z1963,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1963,Z1963⟩,⟨(R u53 Z2808 53),(R Z6154 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u91 Z535 91),Z3886,Z7190,(R u91 Z535 91)⟩,⟨Z1311,(R (R Z4944 u79 79) u109 109),Z1311,Z1311⟩,⟨Z2081,(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114),Z2081,Z2081⟩,⟨(R u121 Z2942 121),Z6412,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z758,Z4246,Z7424,Z758⟩,⟨Z1476,(R Z5041 u79 79),Z1476,Z1476⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z5709 u106 106) u109 109),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3158,Z6719,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3550,(R (R Z6916 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R Z4484 u109 109),(R Z7755 u46 46),(R u117 Z1067 117)⟩,⟨(R u4 Z1825 4),Z5282,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2715 u114 114),Z5864,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u4 Z345 4),Z3776,Z7073,(R u4 Z345 4)⟩,⟨Z1178,(R Z4650 u114 114),Z1178,Z1178⟩,⟨Z2000,Z5540,Z2000,Z2000⟩,⟨(R u117 Z2846 117),(R (R Z6232 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4092 u79 79) u109 109),(R Z7261 u46 46),(R u68 Z581 68)⟩,⟨Z1336,(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),Z1336,Z1336⟩,⟨Z2189,(R (R (R Z5628 u32 32) u96 96) u109 109),Z2189,Z2189⟩,⟨(R u121 Z2976 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4298,Z7459,(R u1 Z817 1)⟩,⟨Z1509,Z5087,Z1509,Z1509⟩,⟨(R u111 (R (R Z2450 u79 79) u109 109) 111),(R Z5731 u109 109),(R u111 (R (R Z2450 u79 79) u109 109) 111),(R u111 (R (R Z2450 u79 79) u109 109) 111)⟩,⟨(R Z3233 u64 64),Z6749,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3633,(R (R Z6945 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1101,Z4538,Z7821,Z1101⟩,⟨(R u68 Z1862 68),(R (R Z5327 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2739 117),Z6006,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z384,Z3809,(R (R Z7117 u64 64) u128 128),Z384⟩,⟨Z1215,(R Z4690 u114 114),Z1215,Z1215⟩,⟨(R u111 Z2023 111),(R Z5562 u109 109),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2898,(R (R Z6290 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4142,(R Z7303 u46 46),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u91 Z1384 91),(R Z4998 u79 79),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 Z2232 111),(R (R Z5644 u32 32) u96 96),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z3039 121),Z6564,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z895,(R Z4398 u114 114),Z7501,Z895⟩,⟨Z1553,(R Z5153 u106 106),Z1553,Z1553⟩,⟨Z2491,(R (R Z5765 u106 106) u109 109),Z2491,Z2491⟩,⟨Z3341,Z6787,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3357,Z6794,(R u1 Z9 1)⟩,⟨(R Z916 u114 114),(R (R Z4421 u32 32) u96 96),(R Z7518 u46 46),(R Z916 u114 114)⟩,⟨(R u91 Z1590 91),Z5177,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5774 u106 106) u114 114),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3647,Z6965,(R u1 Z176 1)⟩,⟨Z1107,(R Z4554 u106 106),Z7835,Z1107⟩,⟨(R u53 Z1877 53),(R (R Z5343 u32 32) u96 96),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2744 117),(R (R Z6028 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3829,(R Z7133 u46 46),(R u1 Z398 1)⟩,⟨(R Z1230 u96 96),Z4704,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2033,(R Z5575 u114 114),Z2033,Z2033⟩,⟨Z2908,Z6310,Z2908,Z2908⟩⟩,⟨⟨(R u14 Z653 14),(R Z4158 u109 109),(R Z7328 u46 46),(R u14 Z653 14)⟩,⟨(R u91 Z1390 91),(R Z5005 u79 79),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2242,(R (R Z5649 u32 32) u96 96),Z2242,Z2242⟩,⟨Z3072,(R (R Z6600 u64 64) u128 128),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3456,Z6854,(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R (R Z4442 u32 32) u96 96),(R Z7601 u46 46),(R u4 Z982 4)⟩,⟨Z1723,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1723,Z1723⟩,⟨Z2646,Z5798,Z2646,Z2646⟩⟩,⟨⟨Z251,Z3707,(R (R Z7015 u64 64) u128 128),Z251⟩,⟨Z1126,(R Z4586 u106 106),Z1126,Z1126⟩,⟨Z1937,Z5388,Z1937,Z1937⟩,⟨(R u53 Z2761 53),Z6114,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z464,Z3875,Z7165,Z464⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4917 u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2066,(R (R (R Z5600 u32 32) u96 96) u109 109),Z2066,Z2066⟩,⟨(R u121 Z2931 121),Z6370,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z708,Z4218,(R Z7384 u46 46),Z708⟩,⟨(R Z1446 u96 96),(R Z5026 u79 79),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2278,(R Z5686 u109 109),Z2278,Z2278⟩,⟨Z3102,Z6682,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3505,(R Z6897 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R (R Z4463 u32 32) u96 96),(R Z7683 u46 46),Z1023⟩,⟨Z1796,Z5263,Z1796,Z1796⟩,⟨Z2680,(R Z5829 u109 109),Z2680,Z2680⟩⟩,⟨⟨Z323,Z3737,Z7059,Z323⟩,⟨Z1161,(R (R Z4626 u109 109) u114 114),Z1161,Z1161⟩,⟨Z1969,(R (R Z5516 u32 32) u96 96),Z1969,Z1969⟩,⟨(R u53 Z2819 53),Z6174,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4066 u79 79),Z7195,(R u4 Z554 4)⟩,⟨Z1320,(R (R Z4969 u79 79) u106 106),Z1320,Z1320⟩,⟨(R u57 Z2095 57),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),Z6430,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z771 14),Z4266,(R (R Z7433 u64 64) u128 128),(R u14 Z771 14)⟩,⟨Z1487,(R Z5047 u79 79),Z1487,Z1487⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z5717 u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3183 u46 46),Z6733,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3583,Z6927,(R u68 Z160 68)⟩,⟨Z1079,Z4498,(R (R (R Z7765 u46 46) u64 64) u128 128),Z1079⟩,⟨(R u4 Z1834 4),(R Z5291 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2722 53),Z5962,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3786,Z7080,(R u4 Z353 4)⟩,⟨Z1185,Z4662,Z1185,Z1185⟩,⟨Z2007,(R Z5548 u106 106),Z2007,Z2007⟩,⟨Z2865,Z6246,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4100 u79 79) u114 114),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R u91 Z1368 91),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2213,(R (R Z5633 u32 32) u96 96),Z2213,Z2213⟩,⟨(R u57 Z3002 57),(R Z6518 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4310,Z7469,(R u65 Z845 65)⟩,⟨(R u14 Z1520 14),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2472,Z5748,Z2472,Z2472⟩,⟨(R u111 Z3256 111),Z6770,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R Z6814 u46 46),(R u1 Z15 1)⟩,⟨Z940,(R (R Z4426 u32 32) u96 96),(R (R Z7530 u64 64) u128 128),Z940⟩,⟨(R (R Z1603 u79 79) u96 96),Z5206,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5780 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3674,Z6976,(R u65 Z207 65)⟩,⟨Z1114,(R Z4562 u106 106),(R Z7844 u46 46),Z1114⟩,⟨(R u53 Z1887 53),(R (R Z5347 u32 32) u96 96),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2749 117),Z6038,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3840,Z7143,(R u65 Z421 65)⟩,⟨(R Z1234 u96 96),Z4719,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2044,(R (R Z5587 u32 32) u96 96),Z2044,Z2044⟩,⟨(R u57 Z2914 57),Z6326,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z658 14),Z4170,(R Z7349 u46 46),(R u14 Z658 14)⟩,⟨Z1394,(R Z5011 u79 79),Z1394,Z1394⟩,⟨Z2248,(R Z5657 u114 114),Z2248,Z2248⟩,⟨Z3076,(R (R Z6628 u64 64) u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,(R Z6865 u46 46),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R (R (R Z4446 u32 32) u96 96) u114 114),(R Z7639 u46 46),(R u4 Z989 4)⟩,⟨Z1734,(R (R Z5243 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2659,Z5813,Z2659,Z2659⟩⟩,⟨⟨(R Z275 u78 78),Z3715,(R Z7027 u46 46),(R Z275 u78 78)⟩,⟨Z1130,Z4596,Z1130,Z1130⟩,⟨(R Z1949 u46 46),(R Z5407 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2782 117),Z6134,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3879,(R (R Z7172 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1290,(R (R Z4927 u79 79) u106 106),Z1290,Z1290⟩,⟨Z2072,(R (R Z5604 u32 32) u96 96),Z2072,Z2072⟩,⟨(R u121 Z2935 121),Z6382,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z716,Z4228,(R Z7393 u46 46),Z716⟩,⟨Z1469,(R (R (R Z5030 u79 79) u109 109) u114 114),Z1469,Z1469⟩,⟨(R Z2290 u106 106),(R Z5694 u114 114),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3533,Z6902,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z4467 u32 32) u96 96),(R (R Z7722 u64 64) u128 128),(R u117 Z1053 117)⟩,⟨Z1813,Z5267,Z1813,Z1813⟩,⟨Z2692,(R Z5837 u109 109),Z2692,Z2692⟩⟩,⟨⟨(R Z332 u79 79),Z3756,Z7063,(R Z332 u79 79)⟩,⟨Z1165,(R Z4634 u109 109),Z1165,Z1165⟩,⟨Z1973,(R (R Z5520 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u117 Z2833 117),Z6202,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4072 u32 32) u79 79) u96 96),Z7229,(R u4 Z561 4)⟩,⟨Z1328,(R (R Z4973 u79 79) u114 114),Z1328,Z1328⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5621 u32 32) u96 96),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2951 57),Z6450,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4278,Z7447,(R (R Z806 u78 78) u79 79)⟩,⟨Z1498,(R Z5053 u79 79),Z1498,Z1498⟩,⟨(R (R Z2400 u78 78) u106 106),Z5722,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3205 u128 128),Z6739,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3591,Z6934,(R u68 Z164 68)⟩,⟨Z1090,Z4512,Z7797,Z1090⟩,⟨(R u68 Z1848 68),Z5304,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),Z5978,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3794,Z7086,(R u68 Z367 68)⟩,⟨Z1195,(R Z4676 u114 114),Z1195,Z1195⟩,⟨(R u111 Z2011 111),(R Z5553 u114 114),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R Z2880 u64 64),Z6260,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4115 u79 79),Z7296,(R u14 Z602 14)⟩,⟨(R u91 Z1373 91),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u111 Z2220 111),(R (R Z5637 u32 32) u96 96),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z3026 121),Z6542,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z873,(R (R Z4372 u32 32) u96 96),(R Z7475 u46 46),Z873⟩,⟨Z1544,(R (R (R Z5121 u32 32) u96 96) u114 114),Z1544,Z1544⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5755 u106 106) u114 114),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3319,(R Z6775 u46 46),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,(R Z6825 u46 46),(R u65 Z20 65)⟩,⟨(R u91 Z958 91),(R (R (R Z4431 u32 32) u96 96) u106 106),(R (R Z7556 u64 64) u128 128),(R u91 Z958 91)⟩,⟨(R u65 Z1694 65),Z5230,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,(R Z5786 u106 106),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z214 65),Z3683,(R (R Z6991 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1118,(R Z4571 u106 106),Z1118,Z1118⟩,⟨(R u117 Z1903 117),(R (R Z5351 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,Z6077,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z428 65),Z3860,Z7150,(R u65 Z428 65)⟩,⟨(R u57 Z1254 57),Z4729,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2055,(R (R Z5591 u32 32) u96 96),Z2055,Z2055⟩,⟨(R u57 Z2920 57),Z6342,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z666 14),Z4190,(R (R Z7361 u64 64) u128 128),(R u14 Z666 14)⟩,⟨(R Z1420 u32 32),(R (R Z5016 u79 79) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2259,(R Z5670 u106 106),Z2259,Z2259⟩,⟨Z3088,(R (R Z6650 u64 64) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3488,(R (R Z6877 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4452 u32 32) u96 96),(R (R Z7651 u64 64) u128 128),(R u68 Z1004 68)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5247,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2666,(R Z5821 u109 109),Z2666,Z2666⟩⟩,⟨⟨Z281,Z3721,Z7037,Z281⟩,⟨Z1137,Z4608,Z1137,Z1137⟩,⟨Z1957,Z5417,Z1957,Z1957⟩,⟨(R u117 Z2789 117),Z6145,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z515,Z3883,Z7180,Z515⟩,⟨Z1302,(R Z4938 u79 79),Z1302,Z1302⟩,⟨Z2078,(R (R (R Z5608 u32 32) u96 96) u106 106),Z2078,Z2078⟩,⟨(R u121 Z2939 121),(R (R Z6400 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z729 u47 47),Z4239,(R Z7407 u46 46),(R Z729 u47 47)⟩,⟨Z1473,(R (R Z5036 u79 79) u114 114),Z1473,Z1473⟩,⟨(R Z2294 u106 106),Z5700,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6715,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3545,Z6909,(R u4 Z144 4)⟩,⟨(R u117 Z1062 117),(R Z4474 u106 106),(R Z7744 u46 46),(R u117 Z1062 117)⟩,⟨Z1817,(R Z5275 u106 106),Z1817,Z1817⟩,⟨Z2710,Z5849,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z339 4),Z3762,Z7068,(R u4 Z339 4)⟩,⟨Z1172,(R Z4646 u109 109),Z1172,Z1172⟩,⟨Z1977,(R Z5532 u106 106),Z1977,Z1977⟩,⟨(R u117 Z2843 117),(R Z6218 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4082 u79 79) u106 106),Z7251,(R u68 Z574 68)⟩,⟨Z1333,(R Z4978 u79 79),Z1333,Z1333⟩,⟨(R Z2159 u46 46),(R (R (R Z5625 u32 32) u96 96) u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2955 57),Z6474,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4291 u114 114),Z7453,(R (R Z810 u78 78) u96 96)⟩,⟨(R u14 Z1506 14),(R (R Z5060 u32 32) u96 96),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u111 Z2444 111),(R Z5728 u109 109),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3209,(R Z6744 u46 46),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3596,Z6940,(R u68 Z168 68)⟩,⟨Z1097,Z4520,Z7810,Z1097⟩,⟨(R u68 Z1857 68),Z5310,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),Z5994,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3803,(R Z7103 u46 46),(R u68 Z377 68)⟩,⟨(R Z1208 u32 32),(R Z4682 u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u111 Z2018 111),Z5558,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2892,(R Z6278 u46 46),Z2892,Z2892⟩⟩,⟨⟨Z614,Z4126,Z7300,Z614⟩,⟨(R u91 Z1378 91),(R (R Z4994 u79 79) u109 109),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u111 Z2226 111),(R (R (R Z5641 u32 32) u96 96) u114 114),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z3036 121),(R Z6554 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z885,(R Z4390 u109 109),(R Z7484 u46 46),Z885⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5126 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 Z2485 111),(R Z5759 u106 106),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3331,Z6781,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3425,(R Z6844 u46 46),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R (R (R Z4438 u32 32) u96 96) u109 109),(R Z7574 u46 46),(R u4 Z973 4)⟩,⟨Z1706,(R (R Z5235 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2635,(R Z5791 u109 109),Z2635,Z2635⟩⟩,⟨⟨Z228,Z3690,Z7004,Z228⟩,⟨Z1122,(R Z4579 u106 106),Z1122,Z1122⟩,⟨(R Z1919 u109 109),(R (R Z5376 u106 106) u114 114),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2757 53),(R (R Z6100 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z440,Z3866,(R Z7159 u46 46),Z440⟩,⟨(R u121 Z1270 121),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2059,(R (R Z5595 u32 32) u96 96),Z2059,Z2059⟩,⟨(R u57 Z2927 57),Z6354,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R (R Z4204 u32 32) u96 96),Z7372,(R (R u14 Z676 14) u46 46)⟩,⟨(R u91 Z1429 91),(R (R Z5020 u79 79) u106 106),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2267,(R Z5680 u109 109),Z2267,Z2267⟩,⟨Z3098,Z6666,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3498,Z6884,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4457 u32 32) u96 96),(R (R Z7672 u64 64) u128 128),(R u68 Z1012 68)⟩,⟨Z1787,Z5257,Z1787,Z1787⟩,⟨Z2672,(R (R Z5825 u109 109) u114 114),Z2672,Z2672⟩⟩,⟨⟨Z302,Z3727,(R Z7049 u46 46),Z302⟩,⟨Z1153,Z4616,Z1153,Z1153⟩,⟨Z1964,(R (R Z5512 u32 32) u96 96),Z1964,Z1964⟩,⟨(R u53 Z2809 53),Z6162,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3911,Z7191,(R Z541 u79 79)⟩,⟨Z1313,(R Z4948 u79 79),Z1313,Z1313⟩,⟨Z2082,(R (R (R Z5612 u32 32) u96 96) u106 106),Z2082,Z2082⟩,⟨(R u121 Z2943 121),Z6418,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z759 14),Z4250,Z7425,(R u14 Z759 14)⟩,⟨Z1478,(R (R Z5042 u79 79) u114 114),Z1478,Z1478⟩,⟨(R Z2320 u46 46),(R Z5713 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6725,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3560,Z6917,(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),Z4488,(R (R Z7758 u64 64) u128 128),(R u117 Z1069 117)⟩,⟨(R u4 Z1827 4),Z5283,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2716 u114 114),Z5866,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u4 Z346 4),Z3778,Z7074,(R u4 Z346 4)⟩,⟨Z1179,(R Z4652 u114 114),Z1179,Z1179⟩,⟨(R Z2001 u47 47),Z5541,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2847 117),Z6234,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4094 u79 79),(R (R Z7264 u64 64) u128 128),(R u68 Z583 68)⟩,⟨Z1337,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1337,Z1337⟩,⟨Z2191,(R (R (R Z5629 u32 32) u96 96) u109 109),Z2191,Z2191⟩,⟨(R u121 Z2979 121),(R (R Z6492 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4302,(R (R Z7460 u64 64) u128 128),(R u1 Z819 1)⟩,⟨(R u14 Z1510 14),(R (R Z5102 u32 32) u96 96),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u111 (R (R Z2451 u79 79) u109 109) 111),(R Z5732 u114 114),(R u111 (R (R Z2451 u79 79) u109 109) 111),(R u111 (R (R Z2451 u79 79) u109 109) 111)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6760 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3635,Z6946,(R u68 Z172 68)⟩,⟨Z1102,Z4540,(R (R Z7822 u64 64) u128 128),Z1102⟩,⟨(R u68 Z1863 68),Z5339,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),Z6010,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z387,Z3823,Z7123,Z387⟩,⟨Z1218,(R Z4692 u114 114),Z1218,Z1218⟩,⟨Z2026,(R Z5563 u109 109),Z2026,Z2026⟩,⟨Z2901,Z6294,Z2901,Z2901⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4146,Z7305,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u91 Z1385 91),(R Z4999 u79 79),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u111 Z2233 111),(R (R Z5645 u32 32) u96 96),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6566 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z911,Z4406,Z7506,Z911⟩,⟨Z1567,(R Z5154 u106 106),Z1567,Z1567⟩,⟨Z2493,(R (R Z5766 u106 106) u109 109),Z2493,Z2493⟩,⟨Z3351,Z6788,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3359,Z6795,(R u1 Z12 1)⟩,⟨Z917,(R (R Z4422 u32 32) u96 96),Z7520,Z917⟩,⟨(R u91 Z1592 91),Z5188,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5775 u106 106) u114 114),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3649,(R Z6967 u46 46),(R u1 Z186 1)⟩,⟨Z1108,(R Z4555 u106 106),(R (R Z7836 u64 64) u128 128),Z1108⟩,⟨(R u53 Z1879 53),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2745 117),Z6029,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3830,(R (R Z7136 u64 64) u128 128),(R u1 Z401 1)⟩,⟨Z1231,Z4707,Z1231,Z1231⟩,⟨Z2035,(R Z5576 u114 114),Z2035,Z2035⟩,⟨(R Z2909 u128 128),Z6314,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u14 Z654 14),Z4162,(R (R Z7331 u64 64) u128 128),(R u14 Z654 14)⟩,⟨(R u91 Z1391 91),(R (R Z5006 u79 79) u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2243,(R (R Z5650 u32 32) u96 96),Z2243,Z2243⟩,⟨(R Z3073 u64 64),Z6602,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,(R (R Z6855 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R (R Z4443 u32 32) u96 96),(R (R Z7622 u64 64) u128 128),(R u4 Z984 4)⟩,⟨Z1724,(R (R Z5240 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2647,(R Z5802 u114 114),Z2647,Z2647⟩⟩,⟨⟨Z257,Z3708,(R Z7018 u46 46),Z257⟩,⟨Z1127,(R Z4588 u106 106),Z1127,Z1127⟩,⟨(R Z1945 u46 46),(R Z5396 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2762 53),Z6122,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3876,(R (R Z7166 u64 64) u128 128),(R Z487 u78 78)⟩,⟨(R u121 Z1279 121),(R Z4918 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2068,(R (R Z5601 u32 32) u96 96),Z2068,Z2068⟩,⟨(R u121 Z2932 121),Z6372,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z710,Z4220,(R (R Z7387 u64 64) u128 128),Z710⟩,⟨Z1447,(R Z5027 u79 79),Z1447,Z1447⟩,⟨Z2285,(R Z5687 u114 114),Z2285,Z2285⟩,⟨(R Z3103 u128 128),(R (R Z6686 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3527,Z6899,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4464 u32 32) u96 96),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u53 Z1027 53)⟩,⟨Z1802,Z5264,Z1802,Z1802⟩,⟨Z2681,(R Z5830 u109 109),Z2681,Z2681⟩⟩,⟨⟨(R Z328 u79 79),Z3738,Z7060,(R Z328 u79 79)⟩,⟨Z1162,(R (R Z4628 u109 109) u114 114),Z1162,Z1162⟩,⟨Z1970,(R (R Z5517 u32 32) u96 96),Z1970,Z1970⟩,⟨(R u53 Z2820 53),Z6182,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4069 u32 32) u79 79) u96 96),Z7197,(R u4 Z555 4)⟩,⟨Z1325,(R Z4970 u79 79),Z1325,Z1325⟩,⟨(R u57 Z2100 57),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2948 57),Z6442,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z773 14),Z4270,Z7439,(R u14 Z773 14)⟩,⟨Z1495,(R Z5048 u79 79),Z1495,Z1495⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5719 u114 114),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6734,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3585,(R Z6928 u46 46),(R u68 Z161 68)⟩,⟨Z1082,Z4502,(R (R Z7768 u64 64) u128 128),Z1082⟩,⟨(R u4 Z1836 4),Z5294,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2724 53),Z5966,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3787,(R (R Z7081 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1186,Z4668,Z1186,Z1186⟩,⟨(R u111 Z2008 111),(R Z5549 u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2869,Z6250,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z592 68),(R Z4110 u79 79),(R (R Z7292 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R u91 Z1369 91),(R (R (R Z4987 u32 32) u79 79) u96 96),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2215 u47 47),(R (R Z5634 u32 32) u96 96),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3010 57),Z6526,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4311,(R Z7470 u46 46),(R u65 Z849 65)⟩,⟨Z1531,(R (R Z5118 u32 32) u96 96),Z1531,Z1531⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5749,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R u111 Z3257 111),Z6772,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3385,(R (R Z6817 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R Z941 u27 27),(R (R Z4427 u32 32) u96 96),(R (R Z7538 u64 64) u128 128),(R Z941 u27 27)⟩,⟨(R u1 Z1663 1),(R (R Z5222 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z5781 u106 106),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z208 65),Z3675,Z6977,(R u65 Z208 65)⟩,⟨Z1115,(R Z4564 u106 106),(R (R (R Z7845 u46 46) u64 64) u128 128),Z1115⟩,⟨(R u53 Z1888 53),(R (R Z5348 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2750 117),Z6042,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3854,(R (R Z7144 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1235,Z4722,Z1235,Z1235⟩,⟨Z2050,(R (R (R Z5588 u32 32) u96 96) u106 106),Z2050,Z2050⟩,⟨(R u57 Z2916 57),Z6330,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 Z660 14),Z4178,(R (R Z7352 u64 64) u128 128),(R u14 Z660 14)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5012 u79 79) u106 106),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2254,Z5661,Z2254,Z2254⟩,⟨(R Z3078 u64 64),Z6630,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3467,(R Z6870 u46 46),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4447 u32 32) u96 96) u114 114),Z7641,(R u4 Z990 4)⟩,⟨Z1735,(R (R Z5244 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2660,Z5814,Z2660,Z2660⟩⟩,⟨⟨(R Z276 u78 78),Z3716,(R (R Z7030 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1132,(R Z4598 u114 114),Z1132,Z1132⟩,⟨(R Z1950 u46 46),Z5413,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2783 117),Z6138,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3880,Z7173,(R (R Z492 u78 78) u106 106)⟩,⟨Z1291,(R (R Z4931 u79 79) u114 114),Z1291,Z1291⟩,⟨Z2073,(R (R Z5605 u32 32) u96 96),Z2073,Z2073⟩,⟨(R u121 Z2936 121),(R Z6386 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z717,(R Z4230 u114 114),(R (R (R Z7394 u46 46) u64 64) u128 128),Z717⟩,⟨Z1470,(R (R Z5031 u79 79) u109 109),Z1470,Z1470⟩,⟨(R Z2291 u106 106),(R Z5695 u114 114),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3534,Z6905,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z4468 u32 32) u96 96),(R Z7728 u46 46),(R u117 Z1056 117)⟩,⟨Z1814,(R (R Z5269 u106 106) u109 109),Z1814,Z1814⟩,⟨Z2697,(R Z5838 u114 114),Z2697,Z2697⟩⟩,⟨⟨(R Z333 u79 79),Z3758,(R Z7064 u46 46),(R Z333 u79 79)⟩,⟨Z1166,(R Z4638 u109 109),Z1166,Z1166⟩,⟨Z1974,(R Z5522 u106 106),Z1974,Z1974⟩,⟨(R u117 Z2834 117),Z6206,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4074 u79 79),(R (R Z7237 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1330,(R Z4975 u79 79),Z1330,Z1330⟩,⟨Z2138,(R (R Z5622 u32 32) u96 96),Z2138,Z2138⟩,⟨(R u57 Z2952 57),Z6462,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4282 u109 109),(R Z7449 u46 46),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1499,(R Z5054 u79 79),Z1499,Z1499⟩,⟨(R u111 Z2432 111),Z5724,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R Z3206 u128 128),Z6740,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3593,Z6936,(R u68 Z165 68)⟩,⟨Z1091,(R Z4514 u106 106),Z7803,Z1091⟩,⟨(R u68 Z1851 68),Z5305,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2731 53),Z5982,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3799,Z7087,(R u68 Z371 68)⟩,⟨Z1198,(R Z4678 u114 114),Z1198,Z1198⟩,⟨(R u111 Z2012 111),Z5555,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R Z2881 u64 64),Z6266,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u14 Z603 14),(R Z4116 u79 79),Z7297,(R u14 Z603 14)⟩,⟨(R u91 Z1374 91),(R Z4991 u79 79),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u111 Z2221 111),(R (R (R Z5638 u32 32) u96 96) u114 114),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z3027 121),Z6544,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z877,Z4374,(R (R Z7478 u64 64) u128 128),Z877⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5123 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 Z2481 111),(R Z5756 u106 106),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3323,Z6777,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R (R Z6828 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u91 Z961 91),(R (R (R Z4432 u32 32) u96 96) u106 106),(R Z7562 u46 46),(R u91 Z961 91)⟩,⟨(R u65 Z1698 65),Z5231,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z5787 u106 106),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z218 65),Z3684,Z6995,(R u65 Z218 65)⟩,⟨Z1119,(R Z4572 u106 106),Z1119,Z1119⟩,⟨(R u117 Z1907 117),(R Z5353 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),Z6078,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3861,(R (R Z7151 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R Z1256 u27 27),Z4730,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2056,(R (R (R Z5592 u32 32) u96 96) u114 114),Z2056,Z2056⟩,⟨(R u57 Z2921 57),(R (R Z6346 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z669 14),Z4198,Z7365,(R u14 Z669 14)⟩,⟨(R u91 Z1422 91),(R (R Z5017 u79 79) u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2261,(R Z5671 u106 106),Z2261,Z2261⟩,⟨Z3092,(R (R Z6652 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3489,(R Z6879 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4453 u32 32) u96 96),(R Z7656 u46 46),(R u68 Z1006 68)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5248 u106 106),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2667,(R Z5822 u109 109),Z2667,Z2667⟩⟩,⟨⟨Z290,Z3722,Z7038,Z290⟩,⟨Z1138,Z4609,Z1138,Z1138⟩,⟨Z1959,(R (R Z5509 u32 32) u96 96),Z1959,Z1959⟩,⟨Z2806,Z6146,Z2806,Z2806⟩⟩,⟨⟨(R Z517 u27 27),Z3884,(R Z7184 u46 46),(R Z517 u27 27)⟩,⟨Z1305,(R (R (R Z4939 u32 32) u79 79) u96 96),Z1305,Z1305⟩,⟨Z2079,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),Z2079,Z2079⟩,⟨(R u121 Z2940 121),Z6402,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z730 u47 47),Z4242,Z7418,(R Z730 u47 47)⟩,⟨Z1474,(R Z5038 u79 79),Z1474,Z1474⟩,⟨(R (R Z2316 u46 46) u47 47),Z5701,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6716,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3546,Z6910,(R u4 Z145 4)⟩,⟨(R u117 Z1064 117),Z4478,(R (R Z7747 u64 64) u128 128),(R u117 Z1064 117)⟩,⟨Z1818,(R Z5277 u109 109),Z1818,Z1818⟩,⟨(R Z2713 u114 114),Z5852,(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R u4 Z340 4),Z3763,Z7071,(R u4 Z340 4)⟩,⟨Z1174,(R Z4647 u109 109),Z1174,Z1174⟩,⟨Z1984,Z5538,Z1984,Z1984⟩,⟨(R u117 Z2844 117),Z6226,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4084 u79 79) u106 106),(R Z7253 u46 46),(R u68 Z577 68)⟩,⟨Z1334,(R (R (R Z4979 u32 32) u79 79) u96 96),Z1334,Z1334⟩,⟨(R Z2161 u46 46),(R (R (R (R Z5626 u32 32) u96 96) u109 109) u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2956 57),(R Z6478 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z811,(R Z4292 u114 114),Z7456,Z811⟩,⟨Z1507,(R (R Z5075 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u111 (R Z2448 u109 109) 111),(R Z5729 u109 109),(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,⟨Z3211,Z6746,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3613,Z6941,(R u68 Z169 68)⟩,⟨Z1098,(R Z4522 u109 109),(R (R (R Z7814 u46 46) u64 64) u128 128),Z1098⟩,⟨(R u68 Z1859 68),Z5311,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),Z6000,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3806,(R (R Z7106 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1211,(R Z4683 u114 114),Z1211,Z1211⟩,⟨(R u111 Z2020 111),(R Z5559 u109 109),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z2895,(R Z6280 u46 46),Z2895,Z2895⟩⟩,⟨⟨Z615,(R (R Z4138 u32 32) u96 96),Z7301,Z615⟩,⟨(R u91 Z1379 91),(R Z4995 u79 79),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u111 Z2228 111),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z3037 121),(R Z6556 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z887,Z4394,(R (R (R Z7485 u46 46) u64 64) u128 128),Z887⟩,⟨(R Z1551 u78 78),(R Z5128 u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u111 Z2487 111),(R Z5760 u106 106),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3333,Z6783,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,(R (R Z6847 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R (R (R Z4439 u32 32) u96 96) u109 109),Z7576,(R u4 Z976 4)⟩,⟨Z1712,(R (R Z5236 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2637,(R Z5792 u109 109),Z2637,Z2637⟩⟩,⟨⟨(R u14 Z242 14),Z3691,(R Z7005 u46 46),(R u14 Z242 14)⟩,⟨Z1123,(R Z4581 u106 106),Z1123,Z1123⟩,⟨Z1924,(R Z5378 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2758 53),Z6105,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u14 Z446 14),Z3868,Z7161,(R u14 Z446 14)⟩,⟨(R u121 Z1271 121),(R (R Z4911 u79 79) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2060,(R (R Z5596 u32 32) u96 96),Z2060,Z2060⟩,⟨(R u57 Z2928 57),Z6358,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4206,(R Z7373 u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u91 Z1430 91),(R (R Z5021 u79 79) u109 109),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2268,(R Z5682 u109 109),Z2268,Z2268⟩,⟨(R Z3099 u128 128),(R (R Z6670 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3500,Z6885,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4458 u32 32) u96 96),(R Z7674 u46 46),(R u68 Z1013 68)⟩,⟨Z1788,(R Z5258 u106 106),Z1788,Z1788⟩,⟨Z2677,(R (R Z5826 u109 109) u114 114),Z2677,Z2677⟩⟩,⟨⟨Z303,Z3729,(R (R Z7052 u64 64) u128 128),Z303⟩,⟨Z1155,Z4619,Z1155,Z1155⟩,⟨Z1965,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1965,Z1965⟩,⟨(R u53 Z2810 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z546,(R (R Z3923 u32 32) u96 96),Z7192,Z546⟩,⟨Z1314,(R Z4949 u79 79),Z1314,Z1314⟩,⟨Z2083,(R (R (R Z5613 u32 32) u96 96) u106 106),Z2083,Z2083⟩,⟨(R u121 Z2944 121),Z6422,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z760 14),Z4258,Z7428,(R u14 Z760 14)⟩,⟨Z1479,(R (R Z5043 u79 79) u114 114),Z1479,Z1479⟩,⟨(R Z2321 u47 47),(R Z5714 u106 106),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3180 u64 64),(R Z6727 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3563,Z6922,(R u4 Z154 4)⟩,⟨Z1070,(R Z4490 u114 114),(R Z7759 u46 46),Z1070⟩,⟨(R u4 Z1828 4),Z5284,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2717,Z5871,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z347 4),Z3780,Z7076,(R u4 Z347 4)⟩,⟨Z1181,Z4656,Z1181,Z1181⟩,⟨(R Z2003 u47 47),(R Z5542 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2848 117),Z6238,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4095 u79 79),(R Z7268 u46 46),(R u68 Z586 68)⟩,⟨Z1338,(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),Z1338,Z1338⟩,⟨Z2198,(R (R (R Z5630 u32 32) u96 96) u109 109),Z2198,Z2198⟩,⟨Z2999,Z6494,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z825 1),Z4306,(R Z7464 u46 46),(R u1 Z825 1)⟩,⟨(R u14 Z1517 14),Z5114,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z5734,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z6763 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3641,Z6952,(R u68 Z173 68)⟩,⟨Z1103,Z4546,(R (R Z7826 u64 64) u128 128),Z1103⟩,⟨(R u68 Z1864 68),(R (R Z5340 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),(R Z6014 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3826,(R Z7124 u46 46),(R u1 Z389 1)⟩,⟨Z1221,Z4694,Z1221,Z1221⟩,⟨Z2030,(R Z5564 u109 109),Z2030,Z2030⟩,⟨Z2904,Z6298,Z2904,Z2904⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4150 u106 106),(R (R Z7306 u64 64) u128 128),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u91 Z1387 91),(R Z5000 u79 79),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u111 Z2234 111),(R (R Z5646 u32 32) u96 96),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6568 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z913 u114 114),Z4414,(R Z7508 u46 46),(R Z913 u114 114)⟩,⟨Z1568,(R Z5155 u106 106),Z1568,Z1568⟩,⟨Z2495,(R (R Z5767 u106 106) u109 109),Z2495,Z2495⟩,⟨Z3352,(R Z6789 u46 46),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37650 ok37650)
