import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s15516 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7969930289725995352120) (lf 90117) (lf 90117)) (lf 11142112670088899674150) (lf 843875) (lf 8043744273325080887326)) (node (lf 711647915559436422) (lf 68723570860077) (lf 8523817079) (lf 786510)) (node (lf 972878685320454294) (lf 14564335817) (lf 3277077) (lf 1153018271159943182)) (node (lf 88521290481808) (lf 12691792317210438467608) (lf 3424633) (lf 1153035864151556122))) (node (node (node (lf 1335443) (lf 1153035866567475262) (lf 1335443) (lf 1335443)) (lf 93091568025198314593337380) (lf 16712016101) (lf 117653515976750)) (node (lf 1450129) (lf 69823216705591) (lf 136905775325369) (lf 15301853284)) (node (lf 51129505521691) (lf 53331750412365) (lf 3195173) (lf 828746997589819412)) (node (lf 99517413499043) (lf 14765744282) (lf 9060139054) (lf 1153025968949411872))) (node (node (lf 335889) (lf 93696104730989123407855638) (lf 1712305) (lf 119855223881774)) (node (lf 10182728842672787832836) (lf 11953940561512800755716) (lf 1024123) (lf 119855223930970)) (node (lf 2214846479) (lf 14698569923) (lf 3391803) (lf 140752253059092)) (node (lf 3288670247) (lf 138553297944780) (lf 94561624227868) (lf 7010609516003201613862))) (node (node (lf 1812062219) (lf 94905178124558541550665770) (lf 135256306499762) (lf 1032246)) (node (lf 1677910037) (lf 5436416071) (lf 17249042680) (lf 7010456380421731205134)) (node (lf 105014166282391) (lf 48934106488855) (lf 3260753) (lf 1153025968278323222)) (node (lf 12416589993) (lf 8523538511) (lf 16643981340) (lf 1153024870511509552)))) (node (node (node (node (lf 548871) (lf 7305766440476973973564) (lf 548871) (lf 548871)) (lf 97318323159184) (lf 128108474179749) (lf 981871588641816606)) (node (lf 1187857) (lf 68723570810909) (lf 8523800631) (lf 14362083414)) (node (lf 85231410240267290920763402) (lf 6107553867) (lf 3211543) (lf 1153024868229808142)) (node (lf 88521290481808) (lf 16711885015) (lf 3375485) (lf 7010555469509138186272))) (node (node (node (lf 172037) (lf 1153035867104346182) (lf 172037) (lf 172037)) (lf 103916265447589) (lf 892971) (lf 14630469678)) (node (lf 14027202705) (lf 1564858) (lf 136905641238745) (lf 9298140910026889052236)) (node (lf 33537319477269) (lf 12396644407632368042000) (lf 3260711) (lf 855771894291628052)) (node (lf 1026915284316102818) (lf 68725987057755) (lf 9060483126) (lf 6789194542823244169252))) (node (node (lf 598057) (lf 66524279136309) (lf 974965) (lf 837768495193604148)) (node (lf 84022336846697872777953286) (lf 1026932878649893058) (lf 14020088513050675347516) (lf 846754799297921038)) (node (lf 2080595991) (lf 16443482329) (lf 3350935) (lf 6936696430122569564182)) (node (lf 3825541157) (lf 6510305311) (lf 12080021532) (lf 1153025969352065062))) (node (node (lf 13758734475) (lf 105016045559987) (lf 8389566565) (lf 12483035194)) (node (lf 2214797333) (lf 5973286981) (lf 3178761) (lf 6936696425724523053070)) (node (lf 105014032031887) (lf 135804250415303) (lf 3277145) (lf 1153042460952985622)) (node (lf 3959791659) (lf 12913153246644708950046) (lf 112158642372636) (lf 1153029268558086192)))) (node (node (node (node (lf 286739) (lf 1153025970828460092) (lf 286739) (lf 286739)) (lf 12148170915) (lf 57731273252903) (lf 102266124582956)) (node (lf 3288604689) (lf 139100906021037) (lf 66527500640313) (lf 136354072559706)) (node (lf 102815008776331) (lf 14027432133) (lf 3326231) (lf 1153030365788028942)) (node (lf 12013838499) (lf 16711884953) (lf 3359103) (lf 7674674284960909033504))) (node (node (node (lf 188423) (lf 1153042465382170712) (lf 188423) (lf 188423)) (lf 1098979476296319140) (lf 7315693645) (lf 16643981358)) (node (lf 1812127763) (lf 4765294659) (lf 141303956054201) (lf 117656200593486)) (node (lf 1302559) (lf 1728595) (lf 3244337) (lf 140749299908628)) (node (lf 88858040197222780681601030) (lf 68725718605853) (lf 786439) (lf 8560118002699601379364))) (node (node (lf 1253521) (lf 136901614280873) (lf 811059) (lf 138550545711156)) (node (lf 118207768879251) (lf 98531217821732469624815622) (lf 141304224719037) (lf 6124994650483552600078)) (node (lf 34636696838159) (lf 134155184308434) (lf 3260741) (lf 6936768487716607623190)) (node (lf 7046897705) (lf 8523620431) (lf 8456159260) (lf 1153022671488221232))) (node (node (lf 13691617418) (lf 104466222637210) (lf 2040053) (lf 9298140900131284402234)) (node (lf 5972959257) (lf 7047159881) (lf 3293449) (lf 8117288046444081840142)) (node (lf 855771900802187406) (lf 135804116066455) (lf 3457383) (lf 8117288053041151606810)) (node (lf 11879686309) (lf 6510288977) (lf 125352782102556) (lf 1153042462697816112)))) (node (node (node (node (lf 1204359) (lf 1153040264479834172) (lf 1204359) (lf 1204359)) (lf 837768498751226002) (lf 66527500754985) (lf 138550008840236)) (node (lf 10805715087) (lf 138551150198956) (lf 141303956299993) (lf 16643981408)) (node (lf 981871590588432522) (lf 5436465223) (lf 3178785) (lf 1153049057485979662)) (node (lf 88253503491431971867082756) (lf 50033349713947) (lf 3473791) (lf 7010609512704666730528))) (node (node (lf 1237127) (lf 34638441930775) (lf 2105577) (lf 6443089966)) (node (lf 12013756563) (lf 1613893) (lf 9445854497302812229816) (lf 9298140915524447191126)) (node (lf 18144022421519) (lf 1728659) (lf 3522871) (lf 140750105313300)) (node (lf 11275657350) (lf 68725718491165) (lf 117656804573262) (lf 8560081975002093977638))) (node (node (lf 1646745) (lf 136351858458776) (lf 2007219) (lf 12482723894)) (node (lf 963853893275631750) (lf 963880284776317062) (lf 1153060609204125884) (lf 1153003977508569102)) (node (lf 88521357615255) (lf 1761367) (lf 3260743) (lf 7010609507207108591638)) (node (lf 15637749927) (lf 8523571287) (lf 14630469660) (lf 7674692308155511570480))) (node (node (lf 81604190059559036492267526) (lf 33539064504365) (lf 16980549813) (lf 13690994764)) (node (lf 14563877015) (lf 15638012103) (lf 3260687) (lf 1153012773601722382)) (node (lf 53328528793617) (lf 1108004270018969750) (lf 3285391) (lf 8117396139432208695322)) (node (lf 34637904994343) (lf 53332555800609) (lf 10604232734) (lf 7969849224932702535736))))) (node (node (node (node (node (lf 155653) (lf 1153035866164822072) (lf 155653) (lf 155653)) (lf 11142112669538808283150) (lf 1876069) (lf 963857188119035934)) (node (lf 79174434898054) (lf 68723570860061) (lf 8121147495) (lf 16643981390)) (node (lf 1269787) (lf 15638077641) (lf 3293461) (lf 7010591488410552565774)) (node (lf 88521290481808) (lf 12691900403601495359512) (lf 3449251) (lf 1153042461221421082))) (node (node (node (lf 1597587) (lf 1153040264614051902) (lf 1597587) (lf 1597587)) (lf 93091568025198314593337364) (lf 15638241449) (lf 8456159278)) (node (lf 1712273) (lf 69823216705583) (lf 141303956283625) (lf 16912449638)) (node (lf 33537051025429) (lf 101553310987325458780586000) (lf 3260709) (lf 855768595756695572)) (node (lf 125905692565667) (lf 120960977617050) (lf 117656804573230) (lf 1153035864554209312))) (node (node (lf 598033) (lf 93696104730988573316399126) (lf 17248886993) (lf 8456503342)) (node (lf 10182836929063844724740) (lf 13758931139) (lf 1040507) (lf 9298276025712291807322)) (node (lf 4228128799) (lf 14564352197) (lf 3440955) (lf 5903651740395191353366)) (node (lf 3825541159) (lf 6510305367) (lf 11543085084) (lf 1153024869840420902))) (node (node (lf 1171595) (lf 94905178124558541550665754) (lf 8389599349) (lf 6443089974)) (node (lf 2214797335) (lf 5973286983) (lf 3195139) (lf 8117261024846317568014)) (node (lf 105014166282383) (lf 5839052823) (lf 3178841) (lf 1153030366324899862)) (node (lf 15637815465) (lf 5839118367) (lf 16912449564) (lf 7674701315354766327856)))) (node (node (node (node (lf 155659) (lf 7674701321951836094524) (lf 155659) (lf 155659)) (lf 3959857203) (lf 134155989721284) (lf 86869875097630)) (node (lf 2214731791) (lf 68723570745373) (lf 7986798647) (lf 138552827412566)) (node (lf 85232590831888008332066826) (lf 1679437) (lf 3227927) (lf 7674701296663068655630)) (node (lf 10805772432) (lf 14564384921) (lf 3391869) (lf 7674638256163890004000))) (node (node (node (lf 303109) (lf 1153040265150922822) (lf 303109) (lf 303109)) (lf 134702591025317) (lf 811051) (lf 786478)) (node (lf 1204243) (lf 12819316894) (lf 136905641238713) (lf 1135019264605683788)) (node (lf 51129505521685) (lf 14027432137) (lf 3309863) (lf 140748226035732)) (node (lf 1026919682362613922) (lf 53332555816989) (lf 102263641718842) (lf 6936768495413189017636))) (node (node (lf 79791760605869320014184452) (lf 11511025036863824265240) (lf 958515) (lf 12080234548)) (node (lf 84023517438318590189256710) (lf 1630279) (lf 14020088513050675216444) (lf 140747017977870)) (node (lf 34636696870927) (lf 16443449541) (lf 3547567) (lf 7010483406417541988374)) (node (lf 7046766629) (lf 6510272591) (lf 1135006070465789980) (lf 1153035864956862502))) (node (node (lf 11543904394) (lf 105016045559963) (lf 8389566517) (lf 138550948364346)) (node (lf 3825410069) (lf 7047028805) (lf 3211529) (lf 7010483402019495477262)) (node (lf 105014031999119) (lf 119311441649815) (lf 3342681) (lf 6789122479731647971354)) (node (lf 3959808043) (lf 6510321753) (lf 981902372551442460) (lf 1153030368069730352)))) (node (node (node (node (lf 548883) (lf 1153029269363392572) (lf 548883) (lf 548883)) (lf 12148170899) (lf 13208400238713586335782) (lf 117659287601196)) (node (lf 5436088337) (lf 139100905971885) (lf 13872496543863466164280) (lf 138553095848026)) (node (lf 120407194820747) (lf 14832771277) (lf 3162395) (lf 7969930266636251168782)) (node (lf 12013854883) (lf 1117012018962432152) (lf 3383707) (lf 7969822190140798730272))) (node (node (lf 319495) (lf 1098981675319574692) (lf 8389501005) (lf 16912449582)) (node (lf 10403111059) (lf 13356277955) (lf 136904835801273) (lf 119855223881806)) (node (lf 18144022454295) (lf 1761491) (lf 3260721) (lf 990893079265738772)) (node (lf 88859811084653856798556166) (lf 68725987057741) (lf 1106016) (lf 1153024869706203172))) (node (node (lf 1384593) (lf 136901614280857) (lf 111830139851395718072385586) (lf 12080627764)) (node (lf 118208171548823) (lf 98531217821735768226848774) (lf 141304224522429) (lf 6789077437138304417806)) (node (lf 2080563215) (lf 134154915823812) (lf 3342661) (lf 1153018271696814102)) (node (lf 11342766245) (lf 6510207007) (lf 12482723868) (lf 7010609521500759752752))) (node (node (lf 13691617424) (lf 103366643826842) (lf 16712114357) (lf 102263037886522)) (node (lf 5973155865) (lf 13490512069) (lf 3326217) (lf 1153009475066789902)) (node (lf 855771900802154638) (lf 1108004270019068102) (lf 3211625) (lf 1153009475872096282)) (node (lf 12685025453) (lf 6510288929) (lf 138546921832476) (lf 1153049059767681072)))) (node (node (node (node (lf 1204363) (lf 1153042463503122492) (lf 1204363) (lf 1204363)) (lf 1482805) (lf 13282128667113555558440) (lf 11543756844)) (node (lf 11879456911) (lf 138551150149804) (lf 141303956299961) (lf 16912449632)) (node (lf 981886983751221386) (lf 44535523106831) (lf 3211553) (lf 720658405899026452)) (node (lf 88255274378863047984037892) (lf 121510733439131) (lf 3539327) (lf 1153024869437767712))) (node (node (lf 1368199) (lf 31339772698647) (lf 1908913) (lf 6845743150)) (node (lf 14161240211) (lf 11953832472922519257092) (lf 9187586568371679461560) (lf 981902374967394390)) (node (lf 34636831121431) (lf 14698602707) (lf 3227961) (lf 140750239547412)) (node (lf 11208507526) (lf 14832853197) (lf 9060483150) (lf 1153018272770555942))) (node (node (lf 1646761) (lf 1116994424494424216) (lf 2023635) (lf 639030)) (node (lf 963857191877664902) (lf 117661167575174) (lf 139104597278908) (lf 5903651735997144842254)) (node (lf 88521357615247) (lf 48934106587159) (lf 3342663) (lf 1153024868766679062)) (node (lf 11879653541) (lf 6107619359) (lf 786460) (lf 7969840213335401267248))) (node (node (lf 81605370651179753903570950) (lf 33539064504349) (lf 2007269) (lf 13691240524)) (node (lf 12416458905) (lf 14027399365) (lf 3326223) (lf 6936768483318561112078)) (node (lf 10625473221738958618640) (lf 1108003719927611542) (lf 3482023) (lf 1153022670011826202)) (node (lf 26941189316623) (lf 53332555735073) (lf 963857187447881758) (lf 8117423177522647384120))))) (node (node (node (node (node (lf 548869) (lf 1153040264211398712) (lf 548869) (lf 548869)) (lf 1369121227842846736) (lf 57731139018789) (lf 963857190132301854)) (node (lf 86871083442310) (lf 33538661785629) (lf 8121147447) (lf 16912449614)) (node (lf 32437673631771) (lf 15638143177) (lf 3326229) (lf 1153022669206519822)) (node (lf 10805821592) (lf 103972048137830297584074776) (lf 3187075) (lf 1153012774809681952))) (node (node (node (lf 1597603) (lf 1153030369411907652) (lf 1597603) (lf 1597603)) (lf 103916265447603) (lf 16712016073) (lf 12482723886)) (node (lf 11879587985) (lf 69823216705567) (lf 141303956283609) (lf 16644030584)) (node (lf 51129237069845) (lf 12396576851988690042896) (lf 3309861) (lf 140747823333396)) (node (lf 125906229502117) (lf 14698561690) (lf 1116991671687872519) (lf 1153040262600785952))) (node (node (lf 335897) (lf 1515577) (lf 17248886961) (lf 102266661453876)) (node (lf 10182836931263069331460) (lf 125907840311491) (lf 1007675) (lf 1135026961321525338)) (node (lf 17044242358287) (lf 14832787653) (lf 3473723) (lf 1153006177068728342)) (node (lf 7046766631) (lf 6510305359) (lf 1135001672419213340) (lf 7674701309857208188966))) (node (node (lf 1269899) (lf 94905178115550791936065562) (lf 8121131109) (lf 1135026961187029046)) (node (lf 3825410071) (lf 7047028807) (lf 3416479) (lf 6493974567954688507918)) (node (lf 87421577519247) (lf 119311441748167) (lf 3211609) (lf 1153035863883120662)) (node (lf 15637881001) (lf 8523538463) (lf 1032220) (lf 7969849220534656024624)))) (node (node (node (node (lf 286731) (lf 7969849227131725791292) (lf 286731) (lf 286731)) (lf 3959873587) (lf 134155989721252) (lf 11543101484)) (node (lf 3288473615) (lf 103916399665325) (lf 16712130775) (lf 14362329174)) (node (lf 102815008776339) (lf 12249124504285802504266) (lf 3277079) (lf 7969849201842958352398)) (node (lf 2617548835) (lf 136903762043081) (lf 3416479) (lf 1153018272367902752))) (node (node (node (lf 565253) (lf 1153040265822011472) (lf 565253) (lf 565253)) (lf 846777897163571364) (lf 13355992207900459745322) (lf 15301640238)) (node (lf 1543675923) (lf 1564830) (lf 136905641107641) (lf 981902372551442510)) (node (lf 51131384602653) (lf 14027432081) (lf 3522863) (lf 140748628738068)) (node (lf 56628540153895) (lf 68725718605901) (lf 102263641866298) (lf 8560081973902582349860))) (node (node (lf 1187975) (lf 11511308765289750265880) (lf 974947) (lf 119858847760436)) (node (lf 84023517546404981246148614) (lf 98530627489893313900199942) (lf 14020088513050138345532) (lf 5682272792713718054926)) (node (lf 2080595983) (lf 16443482309) (lf 3178821) (lf 1153009475603660822)) (node (lf 3825606697) (lf 8523620439) (lf 442396) (lf 6936804530807277813808))) (node (node (lf 13691388042) (lf 103916399648923) (lf 16980582645) (lf 12483280954)) (node (lf 5972893717) (lf 5973352521) (lf 3227913) (lf 7674566188674247294990)) (node (lf 720663361889681550) (lf 135804250415255) (lf 3162463) (lf 6936696432321592819738)) (node (lf 1417261) (lf 6510321745) (lf 1135024762163740700) (lf 1153035865627951152)))) (node (node (node (node (lf 548899) (lf 1153030368875036732) (lf 548899) (lf 548899)) (lf 12550824099) (lf 1908841) (lf 119858310889516)) (node (lf 5436219409) (lf 103916332548268) (lf 13872496543863466033208) (lf 14630764634)) (node (lf 120409073901723) (lf 14832738501) (lf 3244315) (lf 1153035863346249742)) (node (lf 97867676287139) (lf 1794139) (lf 3408255) (lf 8117396142730743578656))) (node (node (lf 581639) (lf 1098981675520925860) (lf 8389500973) (lf 1032238)) (node (lf 12013723795) (lf 14161600707) (lf 9445854497302812360920) (lf 8456503374)) (node (lf 18144022454287) (lf 1794259) (lf 3424565) (lf 140749836845076)) (node (lf 92370185240710) (lf 53332555702301) (lf 835589) (lf 6789194543922755797030))) (node (node (lf 1646737) (lf 101716906541208) (lf 2023669) (lf 9150611980239078457396)) (node (lf 118208171532435) (lf 963880284776317062) (lf 140754468896988) (lf 6936651389728249266190)) (node (lf 4228112407) (lf 134155184259268) (lf 3162439) (lf 7010591492808599076886)) (node (lf 11879653543) (lf 8523620383) (lf 102263037575196) (lf 7231970450385677025328))) (node (node (lf 1171471) (lf 104466155454618) (lf 16980549861) (lf 1135009369135480890)) (node (lf 10805780631) (lf 14027399367) (lf 3162383) (lf 1153011674090078222)) (node (lf 855771350710796430) (lf 972895731106496662) (lf 3309929) (lf 6936768489915630878746)) (node (lf 12684992677) (lf 6510223393) (lf 10603839518) (lf 1153024871048380472)))) (node (node (node (node (lf 1335435) (lf 1153049060572987452) (lf 1335435) (lf 1335435)) (lf 33538930286613) (lf 13282196222757367775272) (lf 12080021550)) (node (lf 14026940559) (lf 1564735) (lf 136905775456473) (lf 1032288)) (node (lf 18143888236565) (lf 5436465167) (lf 3244321) (lf 828744798566531092)) (node (lf 88255274414891845003001860) (lf 14765744338) (lf 10604306462) (lf 7674701306558673305632))) (node (node (lf 1630343) (lf 34638307581975) (lf 2105553) (lf 8456355886)) (node (lf 945853788618670227) (lf 97926681079912863791333380) (lf 9445854497302006923448) (lf 117656200675414)) (node (lf 2214846487) (lf 14430134467) (lf 3309881) (lf 140750642249748)) (node (lf 1384489) (lf 16980353243) (lf 136348502523982) (lf 8560118003799113007142))) (node (node (lf 900812294652559494) (lf 136351858360472) (lf 2023603) (lf 14630469686)) (node (lf 963857191810515078) (lf 1646665) (lf 1720444884832141374) (lf 6789095451536813932558)) (node (lf 105014166282395) (lf 5973401671) (lf 3457357) (lf 7674701301061115166742)) (node (lf 12416524453) (lf 8523571279) (lf 15301640220) (lf 8117414165925346115632))) (node (node (lf 81605370723245044590043142) (lf 68723570860085) (lf 16443547829) (lf 14362001486)) (node (lf 14563942553) (lf 14564270277) (lf 3178773) (lf 7010555459613533536270)) (node (lf 87046200935750735069642768) (lf 1777753) (lf 3424627) (lf 7010609509406131847194)) (node (lf 34637904994319) (lf 53332287299617) (lf 86867861684254) (lf 1153025970560024632))))) (node (node (node (node (node (lf 155655) (lf 1153042463234687032) (lf 155655) (lf 155655)) (lf 1369121227708629008) (lf 134705812644005) (lf 981871586628550686)) (node (lf 86871016292486) (lf 68723570810925) (lf 8523800679) (lf 1032270)) (node (lf 50031738724379) (lf 5302231115) (lf 3162391) (lf 7010609502809062080526)) (node (lf 10805821584) (lf 12691900407449987383320) (lf 3219847) (lf 6936768493214165762080))) (node (node (node (lf 873787397950750854) (lf 1153040265016705092) (lf 873787397950750854) (lf 873787397950750854)) (lf 101716973740197) (lf 1117020815994978472) (lf 14362001454)) (node (lf 14027071633) (lf 69823216672815) (lf 141303956283577) (lf 16912466044)) (node (lf 51131384569883) (lf 12396644407632502259728) (lf 3227943) (lf 828750296124751892)) (node (lf 810742502202319010) (lf 1810525) (lf 9060335670) (lf 1153042461624074272))) (node (node (lf 598041) (lf 31339772813353) (lf 140753059315888) (lf 8043618184630142189620)) (node (lf 1237015) (lf 15369609413) (lf 14020088513050675347548) (lf 138546921832544)) (node (lf 34636696870935) (lf 14832836805) (lf 3522875) (lf 6789122477532624715798)) (node (lf 3288670245) (lf 8523620443) (lf 376860) (lf 7969849215037097885734))) (node (node (lf 10403045515) (lf 94905178124557991190806554) (lf 8121131061) (lf 8456503350)) (node (lf 5972893719) (lf 5436416069) (lf 3547567) (lf 6789122473134578204686)) (node (lf 105014032031895) (lf 119311441748119) (lf 3227993) (lf 1153040261929697302)) (node (lf 8560118009301034123428) (lf 8523472927) (lf 112156629106716) (lf 1153025970023153712)))) (node (node (node (node (lf 548875) (lf 8560145037491505184828) (lf 548875) (lf 548875)) (lf 12550840499) (lf 134155788124324) (lf 98967589650476)) (node (lf 5435957263) (lf 139100906021045) (lf 2039929) (lf 14630518874)) (node (lf 120407194820755) (lf 121510062301381) (lf 3293463) (lf 1153025967741452302)) (node (lf 11208532131) (lf 136903762043033) (lf 3539325) (lf 7010591498306157215776))) (node (node (node (lf 122887) (lf 1153042464845299792) (lf 122887) (lf 122887)) (lf 1098981675520925874) (lf 8389501029) (lf 835630)) (node (lf 1812111379) (lf 1597507) (lf 141303956185273) (lf 117654187327566)) (node (lf 51131384569877) (lf 114912656949392) (lf 3178801) (lf 846773490995822612)) (node (lf 56628540203047) (lf 51133398229021) (lf 14630838362) (lf 1153018272636338212))) (node (node (lf 1253511) (lf 11511308765289616048152) (lf 974899) (lf 12080382004)) (node (lf 87421443301523) (lf 98531217785703672605851654) (lf 114852565098911132447113276) (lf 5903633721598635327502)) (node (lf 4228112411) (lf 120960776290500) (lf 3195205) (lf 1153012774138593302)) (node (lf 7046832169) (lf 6510272543) (lf 138546787041308) (lf 8560118009296671146032))) (node (node (lf 112161729937546) (lf 104466222637234) (lf 16712114405) (lf 102261024473146)) (node (lf 3825475609) (lf 7047094345) (lf 3260681) (lf 7969714093854136991758)) (node (lf 855771900802187414) (lf 118211661586583) (lf 3318163) (lf 7010483408616565243930)) (node (lf 103915728511141) (lf 6510321697) (lf 8456503324) (lf 1153040263674527792)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153035866433257532) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12550824083) (lf 66527500755045) (lf 11543511084)) (node (lf 1187983) (lf 138551150198964) (lf 13872496543862660726840) (lf 15301640288)) (node (lf 837756402512576650) (lf 120960239378628) (lf 3277083) (lf 1153040261392826382)) (node (lf 55528894308389) (lf 6241869851) (lf 3441023) (lf 1153022670414479392))) (node (node (lf 1171591) (lf 34638441930791) (lf 7315497005) (lf 119852807864366)) (node (lf 14161207443) (lf 115462010077379) (lf 9445854497302812360888) (lf 981902372954128470)) (node (lf 2214846491) (lf 1728707) (lf 3424567) (lf 855787287454646292)) (node (lf 92370185240710) (lf 68725987057693) (lf 1106046) (lf 6936768496512700645414))) (node (node (lf 1384601) (lf 136351858458792) (lf 2007251) (lf 1135006070600597556)) (node (lf 711652314142883974) (lf 109964519030918) (lf 140754468896956) (lf 7010438366023221690382)) (node (lf 4228112399) (lf 134155184308420) (lf 3211591) (lf 1153022669743390742)) (node (lf 12416524455) (lf 6107619407) (lf 639004) (lf 7305757426680649449520))) (node (node (lf 43432789811215) (lf 1548349) (lf 2072821) (lf 117661435084876)) (node (lf 12416393367) (lf 14564270279) (lf 3244303) (lf 6936723447322287325198)) (node (lf 1318945) (lf 1108004270019068054) (lf 3457387) (lf 1153018271965249562)) (node (lf 103365905588388) (lf 53332555800657) (lf 10603986974) (lf 7674701319752812838968)))) (node (node (node (node (lf 1597579) (lf 7969930293024530235454) (lf 1597579) (lf 1597579)) (lf 31339638464533) (lf 13282196222757233557544) (lf 442414)) (node (lf 1319057) (lf 34638576148527) (lf 136905775456441) (lf 138553766936676)) (node (lf 33537319477275) (lf 5302181903) (lf 3277089) (lf 855766396733407252)) (node (lf 99517145063587) (lf 120960977617050) (lf 86870478929950) (lf 7969849211738563002400))) (node (node (lf 204817) (lf 93696104730989123407855654) (lf 2105521) (lf 119853210615854)) (node (lf 83417800140907063963435012) (lf 11953940559313576148996) (lf 9445854496202495295672) (lf 1135026961187078234)) (node (lf 34636831121423) (lf 14430134419) (lf 3359035) (lf 140751447654420)) (node (lf 2751782949) (lf 16980353229) (lf 10603446300) (lf 1153022670817132582))) (node (node (lf 1138699) (lf 1531963) (lf 1728691) (lf 786486)) (node (lf 1253401) (lf 4899528773) (lf 17249050873) (lf 6936669404126758780942)) (node (lf 88521357582479) (lf 5973401623) (lf 3244369) (lf 7969849206241004863510)) (node (lf 15637749925) (lf 8523571231) (lf 835612) (lf 8560136023695180660784))) (node (node (lf 81605370723245044522893318) (lf 33539064438813) (lf 2007221) (lf 14630469710)) (node (lf 14564139161) (lf 15638012101) (lf 3195157) (lf 7674638246268285353998)) (node (lf 10625756950164884619280) (lf 66526963769431) (lf 3252619) (lf 1153024869035114522)) (node (lf 34637770711055) (lf 827491) (lf 86869874950174) (lf 1153030368606601272))))))
set_option maxRecDepth 524288 in
private def p15516 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x239e16f82b10182239c15d48f581ee075c12d48f386d20b520cbc0af023a0302009c4f109fe012402280c1018a004c0cb82be91e30ac415d48ef80ae0e4a008c0c9002206c2476c0fb031523ae22a845b06a123a602a818a8ecf0d8c3b348e78a921412472c0fd0725238e059857c91c3027c44348df85ca13b223cc47909b523760e4802b006203942bb48db81da02b41b080cc86870d0c1a5846084db02e4032826d02352366109825a91af02e423048d5815a03020c8c1910355101e20381aa91a70dac06c48d18966096a467c06500d9145605f88b901951146058810b0196142c28a408780c6021a226c44d08a2233642c858d8b1a0982465c0a300d9179e1d683b10bcd21060528840919306340ce8403084d231e23f885d06a51e2e046808b0f152316030807a9187024c04786e4883f13a4295841e9183014c460433d867a0dda460c05104b915b6179856c833306340cc48bf8512170a266c28b086a133245ec45904e522ee04f8072917313fc28448b780ca0462219c433099922d623f8460916711e426b453b84da1182298c5310a76093a458c20f04e522be0d2840c907311ec41c458b8b1605ea456c4ed09ed22ae1068262915303e406d48a783ae06e2452c05300ae060a451c33306a1228607d825c913f0414131455f841e08ba06bc0f501ad13061078460864b157c1924469885e11a4260489d834207da44dc52d099122660ec81b4912f0aec2a4804a88eb11d426a4877816603dc06b486b88ca105c249458780ce021a2c2c0670101160e1dd8581866a0e722bfc433098115ee1df84d48af3029c0c145758166035a2b7c33b073915b615982d4861b0a84186456b806221da2b0c1e110d5099e14f8266817f00a405f419b8056066a0cec02b033906660158198857b00b415e42bb805a0aea15fc02d057d033601880cc819700c406540c980620322061c029018501e6017807880f700bc03d407f805e01fa03ec02f00f906ce01981b2836300cc0d840c580520312160c02d0581030601480c084cb131413242cf806a0b3a168c03505a10b3601a82cc85a700d416945518af21542294c5790a51148e2bc85228a6715e429944f98af213e22acc5790ac1152e2bc85588a4f15fc293450b8afe142a29cc54b0a7110b62bd842c8aa7160c2c045358b0614d22a4c5490aa5156e2a4856a8a9f15242ad452b8ade15d2292c56f0a5513ce2b78524802f161c00b44f18b0e153a275c5850ad9012e279804a89d313c402544e389d6012a263c4e90095005e271801684c313141304263898a098a260c4c1098d133e26084ce899b1304266457d807215f21abc03d06ad21860ea81b490ab00f442a484b80722182422c1d910950cfe0328844837700ec0dd42d7807a0b5a16ac03d05a90b6e01e82da837300ec0dc4083806e020a043c037010d036601c80d881bb00e406e40db8072036a042c0370109020601b808081af00e406b433d867a0cfc01348958f6e1f3411d875091132224449c03d06e9224638781fb0f91223e39a811d0ef52236246837708ae12e2445c48d08e20e2425c4889891a0dd41bb82b505ad12fe1998352897b12f422a84be910f03f40c5448b88e2104e19a84608803100424581af082510de2608436910b11a421784c989821322441c7b30e72087c3fa45938a260422265c4c1099510de2648593086d220626281eb053e0982205c46f0842102a1b9c38906e513b62bf84ed0095157e2af804a90ff158c283c5850a0d21ae07d886a90fb05f4437c86f0a1521ee2b284ff8b0e13fa43bc0ad01950f5e1eb83c3078a0f1c35843d790ee1ad41eb86bc8d671aec1e586b28d5b0f341e886ac90f31a3c43bc3d90d1115f607c80d68a6f160c29b44538b0615f4229487589ee159e2bf856690e7146427ac58509e921c62b3886f8afe1472436c0fd10d7029402e4869814e062a433c30f078113be02584ef0ad1157e2af84ec90af159c2afc57f0abd20ce04e805c8b2303fc02e457187120dda1abc33b056a0b521a7c34f08ae0d5a2a3c335106514fe2a5854689bb15ec2b8444f898a0a8442b44378b2214fc26184dd089e0982183c3b5086e0c1a432c2ff00b90e8e19a83bb0745144e2c285128b17147c2bbc4ef009514ee2bf853a8a7b15bc29e442d8aee10b2272c4e50b15218e22c845f06a1218605980dc90bf11dc1a8485d866e0ce40134379822a09621bac37908b60dd242dc4c309120a9c26e44878986121c26e455d8af6157242cc4c309b914b62c9859089cf139c296420183d6080242bc20d04c1099e0f5820d04cd164e2c9858889df15e4277485585660b5a0dac03b036908d60e9818f035508b611684590469214e052818a8a3713fc2c3851a90a30cec1cf484f841e09ba426c45d08be0dca425c2f9036d212623f822e862f0bcc17a8316836f00ec0db42d98076075c02e41b7836e009416c4847807a0be402e484583ea01aa421c1f700d514862c38520907f074c41f484181f6062241fc03b031e06da2aac5850aa920f6050806c82270c0c02e410f821e044c013483b8b2614fa186c4c3041a1224133858d09b90c1e1908307061920e60d2840f858e103a2c6c5950a8316342a0425986760e9212bc25900ae095a132c20d04c920de2c98590906b11dc26d418788be09ca0c2c18500a2061a419c3bd0739) (q (ReplayFast.packedGroup 6 0x12a44a58393006a0dac3eb4549811202cc3ba811d01d20114055809d0df600bc4a5440780961d4401182dd080e1f5c12d87d505d21f6c255c36b05a9127e07e80a7045511ce17c82d68097012c3eb82f90887008c16b44098036006401088c684b70be400d80190042102442e81ab042611fc4248461093e109a025c72f003600640108023080e012c3ed80770faa0bfc204897b10ba06ac23f891c80ef0d84070803100520114055801b00420ac411788f9043606ac20182bf0a9a13c42aa850700ee138a117c36100620114055801b09fa14042aa85070aee01de1668965011201dc0dfc131133d012e20381bf0e5e0084182822f0faa110c025825b0355110e06380190042022402e80ff036a2252025c403056203840188029008a012c2a482be880f0b8c16f87db045e1f520dfc72f01c200a40df87db06c60c14018804501560064066850d0aee022402e80fd0f0e024c190c7d908861f8212dc213060a006c00c802110ba1274213422f804210240d5821311b221220dfc0e10156008446d850909fe06fc3ea84090356086c06141bf91b6142427f80e1037e23e4201821b0355089e00d82ff12d61f520dfc2b111b624cc15f41ad81fa25ba022c021008a1f340e187b7037a06d2022c1bd004211cc00c8021003621740de80230e5e01143eb82f9036a1edc0df87ab035a11fc113849f11e6242c21341ad91a206ac203890a808b0064010801b10ba08bc3a881bd035a086c46887db06c201141a984ab08f6096c02c8426808b06f446887db0032008400d885d0092011412b848f08e2127c1c1835108c2159405c84ff0eea065c4d48786835b08bc3a88049008a06f405580c309fa1414283855b06421f5446c87db06c206b44b283d30701236617f80ff09660d2c46888d9046626ce2048426864302ac02280c30a0215441178751009206f41588321057e1f6c20184b3060a109a190c2b10092011419088f9080614042a882be86430d84024804511f213f428085050aaa15442ad83810706123c19049b182b6021a497c92f0701234607f88d0935f0d7c3a849ad81fe0972190c049037a0ac416682bb0642109c18187d8935703fc18283929353027c4d1c31500d908be0de89a30f9a03dc1178254934f0c2c4d2c09f00d9268e0de80210386266a4d0c11d0f0d25a625688fc88fb027c035422f837a008411784738fbe07144cd422f84361cbc0248045037a02ac00d822f11fa11f42398969084d267e04086fa845f02d40de8455045e03dc24f825c92d3015417c82ff0fae1f5406185010aa225a24cec0b7004223f41138406835b06f42838555015600841b080cd05a606b44cdc1b50f6d266609c81350ea202cc3ba499786220cba4cac2e1059921f6071813310fa032a4c9c0fd01320622126c24d132314f4287494d81c225644a6498f826204e44c6c0870df5262e05980d89313018c04b806c930f0d8c1664985866a0e7a4c1c0651085237e01a88de8457006402e42278456089c230498185c20c64191497f891a0b5244bc0350562225a4bec13d1269065e074819692f710241644979863a050403d4977863601ea4a5c029129525d601480ed05da252a4b9c15f010d0b3e1588411059d136623b84d892e3025c035496f813e01724b6c2bb09e2155a23cc29308f125ae16e80550a9a25a64788967861601b24b2c3610195258e057821f017d21c60be88710701258607680c110f60e024afc4d309c125760df818d0339256e199838908e20d4a4acc8b9018100162a58577000a0b324abc17d0a360302089c0a90225255601682e90aed20f641e81f692a719a4150865e92a3087407580be929f03844a6c0ad0191252e2bb8501018123a602c88e892930c4c0364947813e062a4a2c0630105250e119825692831434065493f81ea05840c0493d819621fc1c0493b89ea01e249cc2490cbd24de00d806c926b038c06549338aa21432295c52b09d124c602585490581098e2ca854104c523d6051832e915f0f842fe46af87ce1aba38cc1dd03551c5e04f88ec8deb079412a45a580a6062a277c47d115d06de01881b70db112f62778380836f00cc37c80350e2212f40da8021032616941b781b701b1169601a871100661be425e81b50042234c38b883f0dea24c4238847b11ea1c142d28719125b0be421345a588e212442d248d381f2234a25ec0330df220fc37a80350e22016c02b84bd0e2e0dac49644bd80661be40eb870503b21c64498837d092212f42d2c5a5043e1b2a498c0330df200d4388847f12620dbc0c981ba926300cc37c80350e2206dc4988035125a1c42498c0350e220bdc179805908fe0d4c199833901b124be2a88568925b036401182d486df0dbc1b88460925714740bf41b780b2015c0db457b88ee15ea494c1ff0f6d249e10a826e924b126c253846092470454490811504e9248622f83a4923f0294443491d86a60c541a8491b851e22ca45ac33311690efe1df883492330ef441a49178a7e166c42c440f88f6103a48ac1db0411244e17f82c8922307a4130490f858e102a486c45d04e5242e2048352921306940fb457981fa15e2483c45b0975241608a83a2895302d405b849d8952127423049038042006c068833c9203022c09a817a91ff036447ec0b7016a118247dc2cd09f7153c27d48f9815a030a47bc21504e5) (ReplayFast.packedGroup 6 0xe1603b808901ea08ac17a87d9011e05e64b986fa80ef012c3ef80bf0fb60bc40df872f008a02ac3a8803100ee252c1af80c10a0a156c27e850705e208bc2b58381091e12440bc87cd11421e1a1b0c7cd092208be060887b0705060e208899a80ef1d44018804b017e1f6c0df872f03061f5c1b083850f0e01dc3ea809f080d01de05f87db00961f7c17881bf0e5e00a41588077045e1eac47c821b043e1f342a4c0fb04a9101e00d84070a071f64250c31100d9101e02587df017e1f6c0df872f05e2011420343858fbe1f6c178838483071d4402587df017e1f6c17881bf0e5e01140c182f50fb20d7c20342c18582086c201840503561eaa203c03100520fc41c084bd0ac6023c28384a0870b00a4022801b023a04ac25187750fba1f6420383fd0979060e3a88385030604c409e814902a61e1c3ba86fb013216121c2c03100961f7c05f87db05e206fc3978029008a006c00c850d0a2215dc2ad808900ba0d7c1c287d909461e1c07d87cd09220e0a1c2c2f101260fc43c3838501f612443e64305811e1bea0c1c751017e1f6c0df80ab06be032a05fc1bf00961f7c3978029008a02ac01181830f0e02fc3eb82f7060a1f6404982ef0a06089c3a88031131e131c28380cb06b20b52281c04b0fbe0c143ec82ef03061e1c05f87d705ee06fc3978029008a008c16a809306d61d441fa8031027a0e2e2bb851f02f90c1605f87d705ee0064051805d05ee008c1c582d4817f060c3c381bf00961f7c3978029008a02fc3ec8301060a1d4405980f90eea08ac044809d11be1bec27b8999094b0c7c462430583061e1c18280890116251437d430583061e1c05f87d9027a006c3978305094704ac3ee83f78146252205fc0bf006a011402587df05ca06fc397802903061e1c04985770a020fdc3a880b3032e1dd224cc7e1094a126447e43f7826200d402587df05ca1cbc01481bf008a060c3c38093098e141c1b1856a860b00d4022804b0fbe0b940df872f0052060c2c58786817f00d4022804b0fbe0b940df872f03061e1c04980ab017e1f544a5812b068e1f7205fc035008a012c3ef82e5037e1cbc0148093098e155401080870df60c6c05f4303823a04cc0be4183860a1f5c0c187510062012c3ef83030fb20bbc07e81bf0e5e00a4022836306320fdc17e87d505620b342aa854f098e144404784a18ad61bec24fc131010d0fde00c896e860b03f400c82f712dd060e01181830fae0bdc255418380961f7c18187d9037e1cbc059877501fa00a4022809f0632060c4b981310df6023c46f84f711890c0e180849e859f0bdc1b5824f12d20e4a127c4a106da0e4a0dfc72f01da1f6c0748787008e037c02587df00360064010896f05ee0bf418087d70faa1f641588319134e25b405fc2cf1335012e3978019009603a4076878706061f6a025c549037e012c3d5872f005201140558019049e0fdc3ed830506061e1c05f805d0726022404b80a306b21bec3ec899912b215ac3a880b306d61dd43eb806105c222b44bb40bf860a0114055802101fe1f3410f80bf0a02148c0da88c90f6d0fde12781bf0e5e02ac06085010aa2128c18583f70faa0ba447882c10fae100c49644a38e5e06fc2a48937008a02ac04480a312ea1f621fbc0ab018214142ad8549008a006418a83110fba1f644ba82ed07ee0224049838110ca1e1c07a89ae849f123c0df804b0f561cbc02280ab0182140c29e84a30fb612cc3e6821f049d128e42387d505fe15240df872f008a02ac01184a312ea1f6418884210591128e251837d0a99211e39781bf01560304251837d0a02152402289550a9b022400d8019004201b442e891c8947128c3f044a986d60e4a1c3c90305a90c0e18281ac84b7028c42141bf80961eac397801b037e089c3a8825b0f0e047409587750fba02ec05c83030fb6101c1c382ed05d21f643ea830f11950e1e07080310052011405585770a0215a4061821b043e1f341f98387091e095a203c0890126233c18987d886071e1c4c780e1006200a402280ab003612741a387d506061f5c16f840700da014404485770a1a0e4c1ac8934880f0b7c1858313112e024c3ec4303804623cc1a4846084b7012c00d809f1085089e00c80b30eea04743c380f512dd06fe02a82dd05f20c0c18282ff0fae1f643ed87d501da06fc3a880b3019e26843ba41bf860a1f6c07682ff0faa0be43eb82b106061f6402a80ab00360d8411385550a0e26544b2831b037d033e0148045003625cc03686fb06161532025c72f0052011400d801900961d440598775080e033c3c380f50952096c09287dd12de027c4b9806d062626a417c86fb06161f643ea87d70a9b023c44b425b8e5e012c3a884a90a92033c3c380f5080e0114055801b04b6252c3ea8089108e1f5c4b388e6895303b407587db0f9a12a44ce836d1355152601088c684b7012c3a880cf0f0e03d4203872f008a02ac00c825b10ca1f5c04480351295033e397804b0ea202cc3ba811d01d2101c02280ab003200842a4854d0fb20c0c02e80cf118e252c045898c918f00cc4cd454d80961d4405987750e5e024c44a87db01f20c142a648958126047407480ab11291526397804b0ea202cc3ba811d01d2101c055805500a202242a487d90a9a1f6c44ac3fd026e255a2a6c72f00961d440598775023a03a420380450156))) (q (ReplayFast.packedGroup 6 0x82c13c8910827f09242428492816b0ba405a4081827e02021b0c0e912ad0d3616f8896800b00d4002425b8912096a0cec2f103390d2e058887c8607038c181434381de2402109c20d0425012e047804a865f023c4bc432181ce23e2186c3a90bcd0a1e14388be860b120c43540d981f203620f1c1df03c50bfe17f897a85a3023c3c542cf812a230a160c0e10ad5099e2628266840b0234102893b0a5d0aee0318970836f00bc0db42b9812e2512130c2f310a9096e1508917089d084e0f482a104c102e610980b8849f0a4c459422f88522332115c1e10b2103661b680d8844f028c03941e789e215ca0f1c2ff1365074e237840c837f02bc0768125018106760e880f309d90666050806e80030004001810a8307028c18988ce826714cc28f4113891a0dea06dc0a7110d033e0f18112817f028c25040b98422009a05bc09d065d02d649782ba81570bd416b4081811624aa03fc09f00df0194035404783d60c3200cc0ad1299005e17382b10632261a00ac0e111a90026004805b00ae02e43a8801506b2005c3ed84990725005e00a8305002a0d640c14015808e1cbc00480ab002a1f5c00c806f0fbe077c0f280170f561f343ed821f018614142ad838107e20c82037c0150fae0064023872f001202ac03787db00fe1f5404080b503ba0d8205ac07f0faa020403787db082a00543eb8019008e1cbc004805b0156008c06085050ab60e041f883eb0fb21f7418782c9069a1032040c0b90ea21cbc05987750012014c00d812513461f7203fc2b900fe02d44ad8080816b02e43a8807f01aa01bc3ed872f002a1f5c00c804701661dd400480ab03ba1f3424880b6810302e43a880150fae02d403f836f00de1f6c39780090f56101404081d70f9a08b4248821f08f6195205bc22f023a02fa040c4150012079c00a87d701721d4403f8371016a22d412b407f802a060c3eb406f802a1f5c05c87510012016c022c0230955006605c8751016a002402b805b004600643ef82f105d61f6c3ea836b072625fc1a14019804602e43a880b7016a00643ec80470e5e002402980450156006c0ec81df03ca1edc3d587cd043e005c3ed80c30a02148c0cc81ed05d21f54188806e802f02e43a880b5016e002402b805b093a12a200ac0b90ea202d405b800900ae016c00a82e305be0b943ed87d50fbe12741a5839306da23f200ac04701721d4439780b30eea0024029801b002e1edc0e98015023a04943c387dd1352096c3ea80cf0fb1005605c87510e5e002400b87b703ae1f340e987ab043e07643ef8035008e00a40598775016a015c022896309fa140428285550a4615dc2ad808105a60b3400a82b1033a1f5420b81bf0df601fc1c180db0fb60db41a14081806a0024029801b063e020437d4017802e1bec00d800900a600d4040c08100ff011c05c87510e5e02cc3ba8045015603540af8787023a01fc4a587870012014c00d809312921f6203fc0b90ea202cc3ba872f0f0e047405b87dd073e0e5c2f5401781721d44059877500c204cc098822701161e1c0b087d3063e07fc00b807f002a23ea113c13101721d440598775006a011c3978029008a13b427b84a482670c7c01a80470e5e00a40228017002a0b342aa84c7011602fa00bc035008e1cbc014800900a6011400d801705a60b3420882b10fbe1f540ef81e50f561f340df84e909e604ca0dfc00900a6006c0478502802f02e43a880b30eea018401a80470e5e00a40048053008a02ac00d85570aaa005c26382b1011e140c3ea404781721d4439780b30eea002402b805300b6006c023803f01da03ac3ed87cd03ae0b3c12781e50f6e1f5c47e87df082212b41c9835901aa020437d814d00c20c7c03d84fb05a5060e004802300b60b5205cc0230012016c05c835905aa02e41b187d6817702ec46b40b981721e1c004817980ae1692099c21f033207b403540bf8f0e229400440b980620114055802301c602fc3ba80bb01721cbc01481330fb2024c00c85770a1a25f2099c72f01c602ac00d813d0946256449a40d1831a06c205fc0ab026624d428484ff032e1cba03bc02d05ce15da02ac2f700b9012e030897680330b7417087d705ce0bb43ea87db069623cc230400981a205e403b80b30eea012c3ef80bf0fb60bc40df872f00520114055801b00420024113812500aa1f744d2897313460c2c37d87d5005e15dc271850109e20b04061400980ee034407a817900961f7c05f87db05e206fc39780450156006c00c894b018200d401780090a021f5c37d85510132017417987d5134e0aea068c07701661dd405f87db0e5e1e1c06888950fb10346397807701661dd43c3811d02f2012c3ef80bf0fb60bc40df80450156060c17d894b0032008c01a802f0fae1bec04e82d501a201720c1c17900ee02dc02587df017e1f6c17881bf0e5e011405580190046252c01a802f0fae1bec1a982f5013a11541c3805c82f308ac3eb808900ee012c3ef80bf0fb60bc40df872f015600640bc805d044e03dc3e6849106ba08ba0bcc07702f208ac3eb804b0fbe02fc3ed82f10036008417d87d5056225ac2aa838503060b421c2c0bf0fb608ac182c35d0fad05e63ec8093011e05e43c3422b811201dc00d838501a2035411582f50fb20204182438580ee02cc3ba80bf0fb61cbc01183850f0e22543ec82f505a9) (q (ReplayFast.packedGroup 6 0xd7c0a9838110fe0b0228ac239129d11b623684df09ad0ffe14083fe85e7052436742c985e60b22282c083003e007428282d689e7221c1a944dd83e60a6a01fc03f0086137406544ef85620b320d8c1b101911376286854b0599133e08e80af12950c8e176832310ae0e02265c0b104410906070824088a30e5c1b18450898b027c0c4404f809e062a261c6ad10f10ebe11e85a0840b07f4102430d861a130c1d583af0d55130e18685e2844f0c4c11344bb876a0edc35444b58d6e17ac1db86b8895b05740c24497813e03ec256449581ee00e402e4493812605f2242c1f5057511e6150862488cf09ac14b44658a3205ea229c453051209ec33a44538be609f42ea444b80b2016c12a444981f6214a09fc13f0d490e0e33683830d4d1116336829f0cc110de0e68091040d10c61808832885f1e9c1fa882e885b0ccc42f442b871212d21a0c715063e20a2087c341021e0e82022c2f7008a234a209c47f082510761f8879c80ab00f402a4415852222f426d4407886a0a2c267435b86b616221ffc43707fe112c2c643ff90b2112421b41398eb604e438443bf87ae1aca1ccc3f5103d0e0e14185e486ff1fa420287ae86e3034c1bb413f827e1982151c2a3054e19621adc83710b50d0e33881050cc90cc624485ca8613164c27e43078a561072149c48d097509de199857084cf0074010811a8023142c2938010833307cc0cc426588c202ec1cd811a842f085c13a41b3855a213a09fc1070cda1a1c34e83cb0d1a1a1c34e813f0d0e1a741e985f8827f0de41334107820a1a7408285e5020e1a9c1418463076e132c2c4883b0611041e08285e5027e186c34e81070a8a15740d9867b060e1a1a0d9c69d0d0e0f142c18694820f041409f861b03d2179413f82650206041c0d98694827f041434e813f077a09da09fc13f0a86154c082869d08ee121423c82930ca6119c24a837d06fe0d44199868c827f04fc082830984f218d213bc68704cf0f1434a413f820a1794262827704f60efc48c86530cf61a5409f81070d420ffc218863503d6099c2a283090d0d0c1608f83428137019c04d817285270924329422380c2088a13cc20d110109060568514842719fc1e38680820b0a84082848510b105be2ed83c70bb104fe23b84d709de11144844105820a04fc2ed8107008f011c315413f878e0416082813f106a0ef434783d10cfd04fe09f829309860a0c2e1813f052609f414184630b2e154c08284850b9205bc2ee83ff085e084c2ec83990b8d084e1498283098a08342428597020a154c13e85c902de17742ca84e508d20e9c23183ff08a60cc41ce416f88c613bc203842a827f04fc34583cd0d3504fe199813f08fe16542a085e3042618642cb85530a6e04141508485091e08340b784650d3e0694277842b082a091424b824112860df4063826282df04fc2ca85410bc6084c30c85970b321374082816f048a10ac34f86a3070618ca0b7c553090a124c20a84ef0d3e0c14351413f8b2a150413c85970aa614dc1508485041a19442f1824908ce04fc120823f038a05ba164c2b30591098e22e837684470514228422181ce24f20c6c47f06a105be2cb8553092a16542a0853504f60dc4131822102de088c0c6835b0a1e0b021ccc20d098a179c02385990b2e114c1cc842c89870a04149442d898a07ac216442b834a08b20cdc2a902e1041621583d104ee0a4c0828684831b06340cd442b820a09dc149869a86f709841a94293890a118c2e541058a4a09dc0828293090a0a842e188590b2a15044558103020e06cc30a4105820a119c242861c83670ef44c2410584ee0a8410684850856154c29b853504c6123c12f816f066211dc1bd821b049204fc1118221020a095c24a8241047e071405680e1031a0dfc1be8351074e130c14a82ab03da04c40d980ca86f71494301837b09e60a4c1e3861486f709dc2928603090a0a841de861d05260f34309885906f6165230ec277041a098c30e46038a4a193c14986168a4b09dc12d44f3878e19320d9c50f0337149427981b3060a066a082c277090a0a84106816f0856154c29b8535049204fc1118495048202b407082f106b60e044b085630a0e0414065437b8a820dec42845cb841a0a8411742798542084c13c85ca86f7040c455422f845e0dea2f3c2a710b1084e13f821284b707a412d40dd91fa03722d2c0651349098e15181eb1199041608282a504c621622c8c1410e0d0c26184842c8b0b0f6430144d3822a21421f2c3e50d6d130e3fe84d30ff505be261816e889b11341f288ae889b1abc301416f82de114c215c59710b105be215844c80cf05cc0b78067010515ce38481410f3515ae38481530eb5154646088ec831303f40c4454d83e208b2299c27504e2083c14d452f88ae241a294c45908ba12ea0d8c1b10a4714a4286450580b606d2281c33b08c113a6032811a895b05740c044ab823a1de21c3c211070d12a60a086fc894705043c744a18dd2054c3a4449d827a050436a449989321d1c0a986e6893304f40a086d28923048c3b54483841e0a34139446f851a213a227c92104e510a6032883c882f00e401b8172881b248413a407180ca01c2203c415048a124a200c11504e50d061a0839c870f06840ca4385823223da1c1c4170801046600e802102310dee44d885886e3082c13d889e84f3) (ReplayFast.packedGroup 6 0x68e0d181d287c31a24143c69d07c21a02142c253085d0a0614385e30c320a14328427f850209fc308828b0cd50a062e985c30502178a196c25304a20cae196832b00b919f61e883cd0cf91a162c082a28cff073c2bb467b8f4e0fcc418467589c2206a338c69b0c2e0a2c2ed407b811601ea2ecc5d90ce119ce1f583ef0f4919c634983ab0bc517661db83a90bb104ce09985da8cdf041c34c44378d3619a413e864e820f197c0838668833f08440cf41338d1e0ec434d4091886e0244099466d8d9607ec3964085813a021232dc6d903f61d3a1a1c6c306861b12325c65b0492192a31cc7a107ea2082304c17304d605b2217c25100b90f261e4866e87db10bc1f683ef0f4517fe0a686ea8bbb087c3d744a1878a18e2222c89103f207f437c424b8fa21d4c398824b0fcd0bce0f289ac846b003422285fe83a3018425041cb8bba0bcc09e86088383072c0e881c1046a1ea22b8c0b3116d150604585408943024c2b8449d893a128210ac10d0429177608185dc87af0f541eb45438392150a333c0e111f1033607080cc8c0b07343024665826e050437144a989521e2220bc173082e02cc01346418d3a1a041ee868e8c6f0fbc2ed45d78fce1d4c11c87d089f70db40b94003800624d2109c4fb04250f161e283d1078e18da1e2c641078a18f2249c5e50bae0f442ed421384261a1a005c78d0de6023400543fb87f6124a08dc06500de0a4408d4133826605fa331c01d10851986330877302921d32330c1370cc116861e083a5866a0e9225dc6030f190d062d08340828b0514312425d8976097231dc299052e07d4118412d8c7604b4395463b825618ea32cc08f012a1c02312c6590c49135626a8477052d135626a82968b0f05a42c34661827a1d1213fc27f0506186232cc7650f9608ec401413982721e6a096c12d0e7118ee097879a80171e34379863b0e9a002c3c2421582220854013463b8f2e1d3411d878487ff18ec1ff874102421c9232ac11d02521dfa075c0e101d61d5a232c4650fe518ee1ff811d02561e0a1ffc3ff0ee511963dd84110fd507860f084648c4b1fb43e588030eca1c5404680e50015187e11e823b0ff908de3b0874f046e1d5a0a2c7150f0205143b2430d875a0c3230ec37f0fe5133e26787308a6714cc14c46038e6204743bb459981ca180a0c9c83f032608c20d4c1a9109108b62cc82b6835306a4116461b84d60a62301c23b001512ee02d88ee84f709ec144866a861b0c342ec43ad89760edc1d642d185a2180a309c11d0c2518564c58172856f0adc013461382f6146e28d81968c1f03ac4a544cf81d2133a301c6030e360394393407b80c201ea01fc363016200fa017c031005d18260a086cc83c302440f0446588ca0782168c0e905a1181e057836088cb02542324605839207443d64405805610141758930805f00cc01786d0828f051c28a460381d603a40708746807700ec02e4451829211420cfc19f04610b4607780e30e390b3e208863a83c30b4416786fe83b7076c0f082308c030fec3f643ad8cf20eb43474465811a1bb20bdc0e902f5063e01d818e819b02b406642b58ada0b5415a8354831f02e4013818f046501ee03d84f508c917fe00686348bf70e4c1ac85ef858222e400a45eb85ee0dac07c839289f70f141e88694838b0c6c02584fb09dd07062f581c5039e07043de41c58bd61ed40e287ce8bd7070c0e881cd0f71179e3df81c10fa1092e07082390a2a2644125400b83f6002a2eec13705e5157618f855c85e717740a682f28bbb1b6c0a987428bab07f411e800a8b970b8418c855c8b571c0418d87ea8b430c7418c87108b330b0c01343ff8f4e049439541e983d20ffa218c0370861161617684ca89870c54467447981460bec4cb43df81e221c21edc18f10c1064e0c981b487870f0c1ef860b0d7a0f6c36043e587ea1cfa1efc3df07ca181a1efc3df0b090f3e15385c684ef123413b43c98cc60a8435a43c387860f541e783c90d750f0e23c86090786181223cc3cd078e1802226c3f507e620b21fcc9530ce6199c14f864287af0f4c1e786b0877f0cc42ff860b07961812198c44d07aa0f441e685fa85470f5c26183bf0d810956235827d066106a610881a883bf014412a41b183be079411840b587121a6203cc23902fe21bc2bf401187f203c405a400d854611e430f400b8382004427b8079001600340d840b785ea02da15bc85d056d045e03281168853077412a41a5851a120c0d288390851165e0058003011e22b403d4531837206ec02d802505ad12ee18684bb0d7d081e0728531040d164e06981728b1b116c22b80dc8aff0394064452585da149225dc3ab097513be16f84ee8abf11fc2af44c188fe1302119c47f04650d36016834c8ae30cbc1fa88730a8115760a980e1015a0d8c00789408a4b0fc429245538aa61e840ab86f28aa7050c0a0870e850f0a1c14582890c1d0d6e1ad857e87730ccc1c483b88a8b04142d54113807a00e419d8112846311fc1184287850e1722007c4f90a9601ec00782cc8a8703ac10f824a81a3071c0fc80d0857f0ac416f82be8a8305040be4537817e0fdc1a74373866612341b943b988e20d421dac3b90d8e0ed42f943b987660ee42f7442b891a11c42154023803e008c08d453582522542295c16710ed149e07380ca83a710840e9452581da)))) (q (q (ReplayFast.packedGroup 6 0x1322162c28d0abd0a9e0c18186852312342054283879e173213ac2830c51063e0c7838682eb05040ba41d983b2064a0a7c275029e050c0ab86da84eb09d42ff876e84eb04dc0a086e084c70e6c29d407981c601e209dc20f0825001e003859680f304ec03c41e9886a07a2115c0a9060208aa12ec3cd07a216e208bc0b3022d09260f88914846f22e43334067846e08e4033420590ba0d42099c2a7026507ee07f825c83f308142f341c185ea057a0ccc7c90c3e1d820c3c649081e0d4c39541758c9a1ba20afc31311e9052e22a864681b32174163407f862e0b5a011c1f909b1002e1d58023001601fc13b842b01a61bd203fc257001501c604685d4801701c4011800b01b215ec45d407180fe036400580230af601c203fc0230756222c03f412f805200b439e40d98016008c06c829108ed0366109800b00461352033c23d0f7d0036239844680170eac011888b00160eac011806701a6214c048800c80ef024c03b40678756008c445800b09ba019c005891f075604bc0af80d8825f008c13d80910fe9019e011800b001a13741d5802306b204c4050812f04f6019c08a8416825f04b439c879b0c921d6c16088cf0986060c286830b10260f9440b855905ce024c194400d829600340cc87f4824f05d40e08127025e1c920bac77f0e72049440d415f82ba0444493826f08ba0cf20a5c79702521cd2005c3ab0016008c44540918c9e04fc1e8864a8017008c00582970122052c0ae815b022a105c3e887fd030e1c120a5c09111d205e4027800b052e0eac0a5827508ba117c470837112dd052e005829707560de4048816302c20eac01184170fa21c141e281fb11c21efc29883748123002c14b807f022a084a03fc3ab0046096420b800d911e1e5a005c00b012201fc005809102b60574011814b04f60034408414b83ee045441f838c81230eac011800b0666052c3fa809102ea100420b409180460eac048815f1312238416241758756002c199816102c6027c470860b06ee05d4475414b875609ec13888e104e6058413140918fea1f843bf870902962042005c00b012201c42c182128123008c14086488017024413d81f70016248c109400b80460a242178131107e04b4124816702d2060c168800a84930eac2178491078e0964124409183da008c098879b0fea1f84077809107de0fd433a881703061922207c65502461dca1f2c3e502520fd440b440590460fc44104353823e1c92163c2c708f60d4a162c33308ae24720e0c7410f06048c40d417582ea20fc1e0840f0616008c0db83150cc6070413d87090fc21d6c39c87b31026207404680e1080907160e287ec82eb008c09882c502e904ae398878d02561fc21eec75f0e1a1fe43e384d70fc90e361e28295888a1f9c3dd81ff0e01002e00583f50c49092e028860a838b1fac38087e9038a1dda0c3c1fd078905d63fa87090eb61f0c26b87e08243092c255873082370b8c174882481b324340c34067857205b2006c00d027d008e32983ab0ade194432983ab0046027c47488e10316034c22b837509b6019c221811a80cf027c0c580d300ce0ae40ba4067813e062c06988e106ea23a415484150c8211f2011c65109be194c1d583dd09a204840118067052a0aec30480d90859019e14884e9071a035404b8066804701940b4826b0045048612b841702410d56199835487bb19443298834878b12841e2863f07ba190a162c453086e0f1c162434388ae228a0c3c18706ed0b1616283428ca7084c1de865187560984270464f8d3224e432744918ca604a424841f983f2194233ec7c10fa607ec3834663913220fc3314215842a09ba33dc51f02fd0cf61ba803d0679115e22a845706ed19ce18e88c48c83007c16b4417882e0922001c0310a321474283800309d9105e32583dd027d036606a80d906ce14ec274438d82e605c406a84e884cf0e3c1c6805c8047008c13382a9082d084e10986408cd70aa40ba465d8f321df408e873683370ae40cd46538e42047c393465183fa1bda0ebc1d70369192e32586828c9b1b2408e86de86f7213422c845f06f509864ad826106e514be1ba888906ee0be429746458cce22e44a745dd866a0d4226cc9290df5077e02981de809f013402744d5877a0f2e26a84d887570f2c1f042a7876e0eac3494283854e197213dc27b0c8a0a0c32844ab8bba1f42144c2890d4d048632684ab0256048439044ab89561cca326c76b0f2a049439342498c9a1974124869085130a243294401822a2484200440b88fe102a323c45b06a5102e14284b881ef03dc47f42db862e0b6a162c2890506191a0d1c1a308160b14013465790320d7c3ad4211852209c20d0c297053208440d082308c330aa4033412d825a186440d46498f36195439c460b8b06233c1d24605896212cc06d891f088d166618687f089af02342cc414b839a052a25bc47f1092117425b447788ee135a1fcc3f91021070630281c10f62071c3e7444d8dd205343b64205838607343dd40dd88fe03720e0c1cf038104d6102844d0269081622687a4829701840a582048aff039c076871e826b0fc43d1407b826a01ea1e5c67d0d1a0f2c34343e3847215fa198c3310d7a182c1f186b48c3304b43d381290e81114e22986490506195a308c0a3119d0a8615085cc8b8719cc33d442f8d36176c0e9c2890c9d) (q (ReplayFast.packedGroup 6 0x1e34008870102ca146c3bb4011805a0d64001878d00221ddc205873101d200540458131002e1d4c16085070a3200fc0be4017802e00b41ac80030f1a102c3988015011604c41b583470fd61fa418f82df001e147c0bd402d87c200443bb80030f1a00fc205401780061e343f780f1002a0fcc2a0851d0ace00b41768016805b000c3c680110eee00b42054017850e0e0200ac0110eee000c3c6812b002a1d4c0b387e7002e1fbc1f983e106b200b41f980f105da0e042b38080802f00443bb80150ea6059c3f3800b08fe000c3c6812b0e6204a40c187e10fda0fd418e83e106da0d9c29d83c8802b002c23f80030f1a04ac0088777011601d406380150fa201940c187ed002e1fbc39881290fc2089430485cb07ea09943f5836907c1005e008877700061e3409581830fda038c09883fd05da0f841ac83810ac6141c0154015802a002c10d81310c8a1cc200ac2450016000411d81930f75004639880030f1a03a408184bb00f6000c3c68731020612ec045813102f6000c08184bb0262018439880af0a32144c085878d085a0c7c1cb87ed0fd607043f84007826205ea001c4350ea6000409880030fde03f40038701006e0264218805500ba1fb43f582fd06c61fa400b854f0a2200aa003c0030fde10d43a98001000e0d8c00a400780ea004400187ef0262001c18082fd05ee0712003c4350ea600443bb80030fde03f40008131000e017406d80890fda0c7446284f70a1600ae1608730800f004421a87530eee02c4098803d009a1fac18f802b0a1a001c47687d0805713e42a5804b09de110a008c73102b61c0400887ed0cb2000c3f784350ea600042e580158fd600f417b81ac802305743f3815b0e02000c3f780fd086a1d4c00080a7060200ec02e87bb03fe0eba001c4350ea600443bb815b0e02000c3988525078a1fb2001c01100061dda008c4350ea60d7c09880110fda10d43a980b10a4e142427f810311d2049400a873080230d7c1f88584800705743f3815b0e0210d43a9835f06fa000439880ad0a4a1fb405380ed00ba00ec1a987bb03fe168a000c05300ae062c001877700561e3420580110e6200a43f780f3000206f409883f30b62016c0b28701011605fc28e851f09da06744aa82ed0fe61fa43f682b3061e108c489405b80561fbc3c683f300b6004412285d70cbd016e398802b0fde000c3bb815d02ce05a43c6875308161c04292802c8057015c029818b00ae016c098873100561d4c03983930bf601de1ac800b043608da039c3890f1a000c3bb840b07c200fe1fa802d83061fb2015c0030eee000405988d2800700ac001803f06261fc41f78003007e0c443f4802d062604ac15c8701011606dc00880ef000206f409883e107160d64174834b0fde0dac3a9403f85721c0400880ef020600fc3f6406d87ea1fb201fc60303a100ce18983150fda01dc3f440038002004402d813113121c040bc88f5020606f4029805b0fda00cc3f6878d01de0184039806d003e0b541ac80030ea60dac3f78135065e21d41c04003811603bc05889350006143418288dd0fc207d43d7403385ce0bb43f487ef0ada0b241b2834708ea0e7c2cc4001800200ae0bc878c800f10d43a980e502620d8c0654001806600ac00380010fe2014c039830d082a093c1e54007802203bc0bb802b0fd606f402d81310156057c4c483c10fda1c0401f82e10b56001a055c01101de05dc019877700561fac01a81bd00b604c40af898904b21fb438081e107c20b8402583fd09ee1fbc2768347025d00fe01587eb006a00440de805300b601cc0af8989049e1fb40f0800b05c2183c398400182561fc400880ef00661ddc01587eb006a06f402d8131072a23d43f6860105c2024c0f3838b0a32144c00040338056014c467402b805605e4217402b86161fac0088313062a1fb43f480330f1a03bc049802a80671fac1588011026210d43a980e5006600ac32c815b007e1dda019c3190fd500ae0de834c80231f440bc878d00221fb404981e505d6014c02d805705b21eec01981bd0056233c2678776805704c43e881790f1a00443f682dd03ba1ebc01581bd03ca0bac029805b00ae0b643dd8033012615dc28f81e70fe602ac18a837e83cf1fc409583fa81571f440f282eb03ba1ebc015805300b6015c16c87bb006605e43c680110fda024c0de82dd09c61484098895d0436002c2c540118fa2079417581790f1a07743d7802b00a6016c02b82d90f7600cc0de84790fd2187447a815f06161fc415c87010116079c05582db055e0d6415e801109e21fbc271836b01c61d4a0f3c7f30fd61194158841b03ce0af2175c7f305de0bac221c7ed08f21fa216ec0e90e6104963bb8731024a057c3f840ed8e620b7418082fb05ea1fbc3f487eb01da0ac418f835d059a155c27f80c1018610de10d800a886b03d44a3442f88161e32216c0e9023a07420acc0b302b2035a215c0550fd5105e2e589810e020c2c4c444138126022c3f684310e01103e13e85d2881704ac31b87f0825705dc09543e5826205041e7c0870e010f1602c815f0fe203d41d3837d07d60d0c1f0439b8cb219ca1c6c3f507e620021bcc00b0b910dde00585e48493028412440c9816208f4064437191fa15f211bc23705810d4e01c8892867b1234281432982ba120a18bc48d08e20ccc23042c7886a) (ReplayFast.packedGroup 6 0x206c01a857901fa206c1808041008a1dfc002875b0e72038409885fb000620440b1870900c20e5c2288223102a0d640094003891e0c0405380fd007200143ad873901c201c401582d900b610a400087c30f66000c064870880e306f4002875b0e7203843fa814704720932022c15f024d01060228071014e01041ac8739000a1d6c0c481310bdd01c602083590e7200143ad85ef0f36001409e875a8083011423b8040808b036c0194041830600143ad881b008220541b185db0bda0ea41d984b50b0619da020c81b002600d631b879a80270c0447284710569003e42287c2800b03b41f0800f103210d43cd80f106b20fcc009881305d20e042b3851d008a001440b809306460c2c4c4857302fd0016002881505ea23d4007801306260d3a009c4350f36003c40c83f306b20114009830b006a0c4440b403581e2024c1914013800a205415984350f36003c40c80f107e60d6401a881705da0e042b18989002500d60028815056610d43cd800f103203c41f980b70e12004c28c80330a81004e21a879b001e20641f985730bee1c24045804509ea23143bf816700e20fe2002c4350f36003c40c80f107e60d6402282cb05c60e042b1855509de204c0098817062200141b98698800b004c40b8359001e20641718045086a1e6c07883f30702158c2aa82cd055e13bc40982d30ad200d40728004806b06f420c80d10152207400082ff038e1eca009c359008a003c40c82e3086a1e6c07883f3070215a42ac8093064d003e21a879b006a10d43cd8013102e0fd4049808506d620541ac80450bb6192402087090ae6003c33d404182ca021a009c4350f3601040728012808310d43cd803581d21ce2009c08506d6205401a836706da0d6402284350f3601041f7881b068e0d2439c8033102604bc23084ef0aae155427f84f1098e031415f81bd0026086c20181910f6501061b5881506b210d403e8033026203e402284350f3601040be881b0a320d1c2aa84ef102502161b58815086a1e6c17082df102e204c1a380330c6e206a03ec4350f3617dc09b88e30efd01060988045086a1e6c0be85190a3e13d427583e9072e1dfc0b3816510221c24007807d05ca07f440e80410fc1011602280ed07c1011621a879b008a021440c83f30bee15cc0a181371022161c3bf4085808a0dac40a8319063e205c0428708808b0114076c4350f360fd41f783f3102e206c40c830102bd01160988359086a1e6c022881901de205c18e80ed0e1205940c340ef886a00cc2ed404582621ce421a879b008a1c240b2877f030e039430340ed81260bb41ef4045863e011440a40d18fea072406887b281cb022c15c870881a31fd40e181cd0f860f6c3f040c98262058c0ad88110efe08f4064852301a1038e17182e9102a0acc40940d98ba207a42e040cf86da22d2065c08b094902a617d80a9092900fe0ea803e817b054c38140ab8156047c09487228163074c34d407b816201ea05cc2a10ba502d605e802681670e140d540b1816202d414780b2816b0a3c1bb40b1816205bc458800a8167002c0b740b188da04fa055c76f02461ca2023c6690d3a011c32f4099871a1e4c1f88790812f0fc43774089812a0c92040c28b058d01ee1568210805700ac115407980560a4203ac02b01b101ce015820480e300ac10a406d8056099a031c02b03450176015832c80b700ac142405580560caa029c02b056d013e015822c809b00ac087404b805602e2024c02b12dd010601580ce807f00ac436403d8056158201dc02b10b9009e0158026807300ac02e403787e60e62019c2a7025900ae02785b7005616cc1e385ae805700cc2db802b006e044c01c83d10b3e16f42d381150a8900e601e803906ea17dc05a85a9022a04142d6403784ba0f82019c5b707aa0f9c2dd402d827a1baa015c037007200ac0e5859c805700e401b816c802f1204117401584f6178c13d840f04f61722008c37106da22a2003c69d07ce1a02001c15100e10006001878d00020612001c003000e1ddc00083e50256060c04387ed0e020c741fa85fc800f0004003808b079d001e1f286130e61000e1f285bf0003005400887011312005c288855b0a1a00043f780030f1a001c3a980e30062102c01983f300920e0200bc0070ea604c40154015800e1d4c000835f0fdd0006001878d002a01b400a80030f1a001c3a980110e020004098843101fe1cc43e880ad002e1f9c2eb85150a1e142429e84ff0a8614d43d784850fc1005e39880110e02000c3c6816909760fbc3f88017062602da00bc0110e0202740038753000204c43f583630482086c10e821f0fc21ebc0fa81a7003a020a00ac0070ea600443808001026200543f6843101fe1cc43e88017129e08ec3dd802d05820d8c3f5402d813a141200bc0070ea61cc405687d100221c0404e80030f1a142428384ff0a3214d43f08017008200b40cb8776805b001c0088701026205a419f8120802f001c3a980ad00221c04001878d00f20c0c3f381690eed0056001878d000e1d4c0088701000204c40498731015a00540b487e700f21f4407f8287058214342ac8097082e10aa00ac0070ea61cc405680030f1a024c09884bb06c1001e39880110e02000c3c6800701261fb4031853700061e3400080f90825001e00a80110e0205943bb80030f1a047400340158006))) (q (q (ReplayFast.packedGroup 6 0x1441c780788047171c014802303da123c2e985cd006209f40668489011a216a018c2790a7e163c2cd888510b617c448785e901a210ca011c0750ba6032401180d904f214fc2cd885b0bc9008e011806304b600c2046c59b011a06bc2ef4003818a03a400140d3876e133205cc32908dd02ae05d8002805b054c016404787721da4023807d826201b2023c0d31062170c1f88869105d010648e80ca8013002424d807d0b02002438b849b096204ec15482350172010402383f7006d011e11a82a90bb602ac0818046808310f415c803700ca010205cc2a9046a1e6440683f30bb608d415487990e6e04740234021803a00840c7407d866a01f2058c0b9016103e605c85d881ef02e42d0401581720052079c0b9051103c605c827a81df02e40d040ed817204ca074c0b90501039e05c863a81cb02e429940e38172186a070c0b90759036e05c846681a302e41da40cd81720e0a05dc0b909c1025605c829880df02e4319406381721712018c0b90b9d00a605c85e2804702e42f940098936008c004802904d2122a014c0230012126c25384b1081a098c2ee402381720a5c004401b81720a5a004c49b094e077c004843f089e045405d8065130601bc4678063055a249c38c40098936008c25384af087a12c424788fd087e02e400d8021002a077c00482a9046a202c407880d0eb21cdc1768095039e15fc0188029083e100c38c8842804702e400a844b087a126c25384b1095e123c15482351016203c40682ed087e1f4c04a81cf00460864492850301ee1d6401880e703ae0d5c3e08809082216d41834023901e202c22581df004a007404188a705ae1c1c3e0802310120c6c16740cb81720f02064c0b904fd031605c829a818711bc241828d02ba014a03bc0b900ed03061078317075502f618b82a28173151c10940b7815e0c2406040b387ae0cc2056c82307e61e82046c29f041a07ac27385390406080411f8243011a0734103407784fe01da03dc3f500f5008e011867c815308a44538194814712a40ab81430dc9024e0288574811f05043b5408b829a04dc373407d88fe0894230407b87e61c4a02dc635090e18ba029c20f00b601f422381b1011e01ec045820f00b609cc22381a503ee22740f18065084e102417c80528117016c045808f841e016c03e8447036221244d6807b80b601f42238425041e09cc427808f055a059c444807a811f016c107844709662122045c91b000604d4338407d841e0924119405b80b601f2042c1150545016e042820f04e610f448d805b036604541a188b510ce052a042c20f04e6213c295855e80fb083c13981830d09016e180820f0146212411981dd00b626b203dc13507c101de14c800280eb02e42f2407185061792036c0670d3201b408380710d1e0ef426983e080e30e54109406d80ce1a6434d81070c561a74231865f00da1a3c08a89050cf20d6c1d383a080db1a74231865f10b6165427285db00160ec420384690c2e069434b40678bea17e41e885f6800b03ec0024045846e10dc2f7400580160012021c8e10086113c03d804304e6011422c845f1239011602182730b42218a021c09f0c16011404f815d030203f42d28983092e157c032811900ea010a022c26f08be116413885a511c22472021c8a5016501060b8814f0bed00de01b841d0f3d00fe05e8754807b227401cc0690076063201ac11b104e0b7c415402b8156197200cc1370195004e03689ac801f019c0cc400583be0602001c00f000603943cd4003801e004c384808d0fc2023c40b804300062064002875b0e7202b407086570ad6149c288855b0032206c11381f10892220c11b401987d60e02009c00f0086000c40c80050eb61ce405689b1010e26243bf81310cae149c28484ff037e206c189881707e2132a007c0031032003c00983f1102d004e00780031032004c40a83eb0382206a009c0130e12000c40c80050eb61ce4171855c8027021c0018819000a195c3ad8739015a038409885270a1213fc19084370181003e00180050cae000c40c80050eb61ce405680e1001e004c00c81bd070208842b284ff0186086c24f8549027100660078003103200143ad873901c200a401884bc8027003c0018819000a1d6c39c80e1005200c425e87f500062064002875b0e7203841c085630aca141c27f80cd048e0c82007c00310320bc417180e3103a11cc40a4003800a1d6c0018817006a1dfc0a4802b000a1d6c01a877f0292000c40b8739015a038401c879b01fa003c00580c10bde006427e850106b20d8c27a8507102a0bdc1c980130fea0f8c11d88110f86058c01f839b0e11003e07e80050eb600d43bf81490006205c39c821b0cce08dc27e850106b20d8c2838815129e0bdc1c980130fea12dc11d800e806b000c40b8739000a1d6c01a813100721e6c07e815b02ba1c24408808f0b96205417b80410016086c333823709fa14041ac85070726145401e40418e7200143ad8003102e00d401c879b02b61c2404785cb102a0bdc0ae881101fa04c405680e1018200642fd8501047200f600987f4807304c4056809307ea0d8403b83e0806b000c40b80050eb600d43cd813d07ea17da01ac9930006205c002856b005717dc1fa84c50f35004e002875b0e7203840148031007a12cc000881d012a0bbc33f40038602057c1808041008a) (ReplayFast.packedGroup 6 0x3419e837b002a004400c825100f2004c0508446801b00640088009055208d4007800d0002262c1f0840500ea01e404d84468037004413082a28033007400c801b07c20004006898b0552008400f809d046a00da010c00f003a006400d82a90002003430a401b8022005423f848d052610e425c4019803a003c0068011002a11fc0008159095a26c40bc88530316029c00c83e10036223200cc1310022005401088490a52076400c402181de06d400cc23500310076470800f00220e24000800d13160aa415c8172801f0614003400d8022005402b8253001a02540d4884908420e44294400d801e10ec0078011002a094c00e8529001900761c88010801f00441c8800f000e000400e83e10042059c11a803f087a00da010c011002a094c080401f8c32001a00ec011002a094c23f8031003710e4149400f8022005412980570002056425680fd136206140c980d9002200541298131046a0f8400c843d001d004600888e1017600040088159030a057411a873b104601043b04011800202ec337801b0022060c2e14011817619bc00d8011002a11fc000801d00ca02fc1aa401d817619bc00d81830001006e000802507d900460fd80bb0cde001c000803301de0044012804c8023000413680e6800f001c155801100ce021c00d40118002045c003c2ad002200040038067010e006c032809300d500461568067010e154a000c011030a002c23f801d00020b0c19b809f09e50006010801d000201a40088185001600040bc801f03720e1c01583450052009c06a82a2804300040088185001602e401a804b005e00b40104035803a01a4000402f80220614005802711c21022015c3a3003900a602580b4803f007c00e800100220614005803d003a00040348011030a002c23f80b90e2e03bc4708072803f00440c2800b000205e42248193070e247c01c801d800200440c2800b017205e44748049131203d4335401180020044005848303350036031854c8003004401580010016030404a40018056017c062809501ca083c15d88bb013e11f4156830b127e014400f801d00b606ec017802912be089c18a800d0e2e23840c5812f006a051400081f90682037c044402980fe02ec47080010cb600a4022866c80bf017c05d83fe80bf0aec01580c5012a0044304820f08fe03dc18a83bb0546033c25f402b80c2017c45882a9046a00aa030c05f02f2018404f88e111da21240d484210a51018602f88b1019202aa02fc00b002101460ed820880870a5402d400f852a003a020c35f008900fe11a82a90159009611a82a9030618e2010c025004100f6470803c805b1c5c073402980de1d8c1af882a8007000c03b80e300a5008e0ed81b1088d000e00a8017000500461d28041005a0044011801508fe00a401f80dd00290106011801508fe00a400883511146163201fc333008100b600888eb08b60044011801508fe0e9402040118046005423f80110051008e043802d005200fc2c68022807f00b41998023874a00a406880cb123a116423f8471004609ca016c3a5030a019c074805080530e940338185078609dc05d86608047005c062401b804600b436b81410e95006600c83f107b900663ae87c50e161f8c26b87f6800f061400c81f3003209ac043801700ce028c21e808d0712001c1ea83d300f618f200cc08700ce006415680cc8033019c0d9801b07aa03cc2f24017802e024412b80190052002c03880bb0ff900a600b809104ae00640438067005200fc02184a30e05010e0ab81430dcd00fe0ac821701ad00a601f815702aa1b4a00cc043005201f400c816b02c6018400b825705a204c4048825f01020274041843d00be02dc39a4081802e095c04885db017602cc4014061802e095c04880bb0ef5006603e80430052005c12b80910262097c2ed80bb0ef61cd438280af00c2042428b84f90032058407580b680331c143bd816d0f2e0fcc00c88050bd61ffa03ec029002e095c0488067030a01f2014c587002e036c021825701220204200815d0bb602ec3cb80b307de200c01488068103019c00b82570122176c0c284991096238c04c857106760202021c01704ae02440058067030a022c04380430931022e033807d810e022c04786dc808715d41258570803702c42ed401781760a3400b80b9003621042af401b851a010c00bc28d00a5005603e8185003601f400a801700ce03c408b8087093902060c1839c804700b40a181570d9d005600d808100fa019c00a8023002d00a618980ca8047008c0438174804701f403380870899001e0038066802f174c2e4807d005209f423580230416019c2f285e1054a005a040c18500fb002c01485d306f2179412a85cc80df0d743b3405b80fa171c005820f00de162441b805b053a020418b862680df18ac03785c7076e002c06984690c1a069431640818c6a0f64491862880fb18d4040807d053a248c1e382748103025c2e3806f0c62183423180810a5a016a04bc5c7001602ec061407b806e07f403d80970dd903a607680f90bb500b60aa802c808b04c402240d9891a14ba068c34900210336066879902ae1ba2066c1430b2102ce1fa8796801f003c31183cd0c41023605983be80f312cc17940758c0a1542031c1ef0461016604a84c1018900ee19b8339031e00ea028c6650ee20534378403180b2)) (q (ReplayFast.packedGroup 3 0x4400080050012003c05d800300a605cc009836709f60162009c009041e11fc00780050022000405d800302e60dbc063859300a604340888131002a013c054819f00aa004a00ac0090002045406580e1008d004e00280bb026a01b2006c00d00110046004820f062e0024007800d810a0002002c001095a002400280a5030a05e400580b90411001600680110026003400081590012001403a8185041e045401188a111d222241514013814e23b4220800d0023002400089b1030a05e40058193008500360048001030a002c08a820f017a02ea004c01900220054000800900ba1842004c0190022005423f801b0012) (ReplayFast.packedGroup 1 0x124c00280010016001a000c00900060b14004800500060a34029820f002e0004032803b1249000e007800d0576)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15516 : (runProg 6 (evenMask 217) (s15516,get4 s15516 0) p15516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h70 h74 h78 h91 h96 h106 h111 h112 h119 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u6 := (R u70 Z228 70)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u119 (R u117 Z2737 117) 119)
  have u113 := (R u119 (R u117 Z2742 117) 119)
  have u125 := (R u119 (R u117 Z2743 117) 119)
  have u101 := (R u119 (R u117 Z2744 117) 119)
  have u85 := (R u119 (R u117 Z2745 117) 119)
  have u55 := (R u119 Z2806 119)
  have u115 := (R u120 (R u119 (R u117 Z2833 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2834 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2835 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2836 117) 119) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have good : Claims4 f s15516 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z7718,(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1151 u55 55),(R u57 (R u53 Z2518 53) 57),Z5021⟩,⟨(R Z329 u103 103),Z1509,(R u57 Z3000 57),(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112)⟩,⟨(R Z595 u74 74),(R u68 Z1862 68),Z3417,(R Z6981 u64 64)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z2264 u42 42),Z3860,(R Z7387 u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z7786 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1310,(R u120 Z2703 120),(R (R Z5213 u87 87) u91 91)⟩,⟨(R u70 (R u68 Z372 68) 70),Z1566,Z3088,(R (R (R Z5642 u32 32) u96 96) u127 127)⟩,⟨Z656,Z2032,Z3489,(R Z7057 u74 74)⟩,⟨Z895,(R (R (R Z2345 u101 101) u111 111) u125 125),(R (R Z4196 u87 87) u91 91),(R Z7460 u64 64)⟩⟩,⟨⟨(R u4 Z153 4),Z1364,(R u120 (R u119 Z2895 119) 120),(R (R Z5291 u87 87) u127 127)⟩,⟨(R Z462 u42 42),(R Z1738 u42 42),(R u57 (R u53 Z3110 53) 57),(R (R Z5822 u112 112) u127 127)⟩,⟨(R u47 Z714 47),(R u121 Z2126 121),Z3591,(R (R Z7169 u64 64) u74 74)⟩,⟨(R u4 Z976 4),(R (R Z2398 u78 78) u112 112),(R (R Z4753 u78 78) u91 91),Z7588⟩⟩,⟨⟨(R u1 Z186 1),Z1469,(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R (R (R Z5442 u32 32) u91 91) u96 96) u127 127)⟩,⟨(R u4 Z548 4),(R u4 Z1825 4),(R (R (R Z3313 u96 96) u112 112) u127 127),Z6923⟩,⟨Z737,Z2198,Z3692,(R Z7264 u64 64)⟩,⟨(R u68 Z1013 68),(R u47 Z2418 47),(R (R (R Z4835 u32 32) u78 78) u96 96),(R Z7651 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z7734,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1229 u87 87) u96 96),Z2602,(R Z5035 u127 127)⟩,⟨Z334,Z1519,(R u57 Z3012 57),(R (R (R Z5618 u32 32) u96 96) u112 112)⟩,⟨Z620,(R u53 Z1885 53),Z3424,(R Z7000 u64 64)⟩,⟨(R (R Z809 u96 96) u112 112),(R u106 Z2271 106),Z3873,Z7425⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z7822 u64 64),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1325,(R u53 Z2725 53),(R (R (R Z5239 u32 32) u87 87) u96 96)⟩,⟨(R u68 Z379 68),(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127),Z3092,Z5685⟩,⟨Z664,(R Z2056 u56 56),Z3503,(R Z7073 u74 74)⟩,⟨(R Z913 u66 66),Z2351,(R (R Z4344 u91 91) u112 112),Z7501⟩⟩,⟨⟨(R u4 Z157 4),Z1398,(R u57 Z2914 57),(R Z5339 u127 127)⟩,⟨Z514,(R Z1761 u66 66),(R Z3180 u64 64),(R Z6891 u74 74)⟩,⟨(R u47 Z718 47),(R u106 Z2174 106),Z3613,Z7192⟩,⟨(R u4 Z984 4),(R u47 Z2405 47),(R (R (R Z4786 u32 32) u78 78) u96 96),(R Z7604 u64 64)⟩⟩,⟨⟨(R u70 Z264 70),Z1474,(R u57 Z2951 57),(R (R (R Z5514 u32 32) u96 96) u112 112)⟩,⟨(R u4 Z557 4),(R u4 Z1833 4),Z3351,Z6936⟩,⟨Z745,Z2223,Z3729,(R Z7289 u64 64)⟩,⟨(R u53 Z1032 53),(R u47 Z2423 47),(R (R Z4848 u78 78) u127 127),(R Z7666 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7740 u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u121 Z1270 121),Z2623,(R (R Z5102 u32 32) u96 96)⟩,⟨(R u4 Z351 4),Z1535,Z3072,(R (R Z5629 u32 32) u96 96)⟩,⟨Z639,(R u70 Z1963 70),Z3430,(R Z7021 u64 64)⟩,⟨(R u65 Z845 65),(R u106 Z2284 106),Z3880,Z7438⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z7845 u64 64),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R Z1338 u74 74),(R u53 Z2759 53),(R (R (R Z5244 u32 32) u87 87) u96 96)⟩,⟨(R u1 Z398 1),(R u1 Z1663 1),Z3097,(R (R Z5724 u103 103) u127 127)⟩,⟨Z705,Z2083,Z3547,(R (R Z7117 u64 64) u74 74)⟩,⟨Z938,Z2358,(R (R (R Z4443 u32 32) u96 96) u112 112),Z7520⟩⟩,⟨⟨(R u68 Z168 68),Z1435,(R u57 Z2927 57),(R (R Z5350 u32 32) u96 96)⟩,⟨Z523,Z1789,Z3197,Z6904⟩,⟨Z722,(R u106 (R Z2185 u74 74) 106),Z3637,Z7228⟩,⟨(R u4 Z990 4),(R u47 Z2409 47),(R (R (R Z4812 u78 78) u91 91) u127 127),(R Z7642 u64 64)⟩⟩,⟨⟨(R (R u70 (R Z279 u66 66) 70) u78 78),(R (R Z1497 u85 85) u125 125),(R u121 (R u106 Z2975 106) 121),Z5564⟩,⟨(R u4 Z564 4),(R u4 Z1838 4),Z3357,Z6942⟩,⟨(R Z755 u111 111),Z2235,Z3789,Z7303⟩,⟨(R u70 Z1114 70),(R u47 Z2459 47),(R (R Z4893 u78 78) u127 127),(R Z7684 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7762 u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1282 u91 91),Z2675,(R (R Z5125 u32 32) u96 96)⟩,⟨(R u68 Z365 68),(R (R Z1550 u78 78) u96 96),Z3084,(R (R (R Z5635 u32 32) u96 96) u112 112)⟩,⟨(R Z647 u78 78),(R u47 Z1982 47),Z3469,(R Z7036 u64 64)⟩,⟨Z885,Z2313,Z3884,Z7444⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),Z1347,(R u120 (R u119 Z2890 119) 120),(R (R (R Z5261 u87 87) u103 103) u112 112)⟩,⟨(R u65 Z430 65),Z1712,Z3101,Z5794⟩,⟨Z710,(R u121 (R u106 Z2119 106) 121),Z3579,(R (R Z7136 u64 64) u74 74)⟩,⟨(R (R (R Z968 u87 87) u91 91) u115 115),Z2368,(R Z4520 u103 103),Z7576⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z1443 u91 91) u96 96),(R u121 Z2934 121),(R (R (R Z5418 u32 32) u91 91) u96 96)⟩,⟨(R Z543 u91 91),(R Z1815 u115 115),(R Z3207 u125 125),(R Z6916 u64 64)⟩,⟨Z732,Z2189,Z3647,Z7248⟩,⟨(R u68 Z1006 68),(R u47 Z2413 47),(R (R (R Z4830 u32 32) u78 78) u96 96),Z7646⟩⟩,⟨⟨Z302,Z1505,(R u121 Z2979 121),(R (R (R Z5591 u32 32) u96 96) u112 112)⟩,⟨(R u68 Z581 68),(R u68 Z1854 68),Z3386,(R Z6970 u64 64)⟩,⟨Z767,(R Z2240 u111 111),Z3823,Z7349⟩,⟨Z1134,Z2467,(R (R (R Z4990 u32 32) u96 96) u127 127),Z7700⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7722 u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1155 u55 55),Z2560,(R Z5022 u112 112)⟩,⟨(R (R Z330 u87 87) u103 103),Z1510,(R u57 Z3001 57),(R (R (R Z5605 u32 32) u96 96) u103 103)⟩,⟨Z599,(R u68 Z1863 68),Z3418,Z6983⟩,⟨(R (R Z806 u78 78) u112 112),(R Z2266 u42 42),Z3861,(R Z7394 u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z7790 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1311,(R u120 Z2705 120),(R (R (R Z5221 u87 87) u91 91) u127 127)⟩,⟨(R u70 (R u68 Z373 68) 70),Z1568,Z3089,(R (R (R Z5645 u32 32) u96 96) u115 115)⟩,⟨Z658,Z2052,Z3493,(R Z7059 u74 74)⟩,⟨Z897,(R (R Z2346 u101 101) u125 125),(R Z4220 u87 87),(R Z7478 u64 64)⟩⟩,⟨⟨(R u4 Z154 4),Z1367,(R u120 Z2902 120),(R (R (R Z5297 u87 87) u112 112) u127 127)⟩,⟨(R Z464 u42 42),(R u106 Z1743 106),(R u57 (R u53 Z3116 53) 57),Z5835⟩,⟨(R u47 Z715 47),(R u106 Z2164 106),Z3593,Z7173⟩,⟨(R u4 Z978 4),(R u47 Z2402 47),(R (R (R Z4755 u32 32) u78 78) u96 96),(R Z7596 u64 64)⟩⟩,⟨⟨(R u70 (R u65 Z202 65) 70),Z1470,(R u57 Z2947 57),(R (R (R Z5457 u91 91) u103 103) u112 112)⟩,⟨(R u4 Z551 4),(R u4 Z1827 4),Z3319,Z6928⟩,⟨Z739,(R u47 Z2207 47),Z3725,(R Z7277 u64 64)⟩,⟨(R u68 Z1015 68),(R u47 Z2419 47),(R (R (R Z4836 u32 32) u78 78) u96 96),Z7654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z7735,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u57 Z1242 57),(R (R Z2607 u113 113) u118 118),(R (R Z5041 u112 112) u127 127)⟩,⟨(R u4 Z339 4),Z1520,(R u57 Z3014 57),(R (R Z5623 u32 32) u96 96)⟩,⟨Z621,Z1924,Z3425,Z7003⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R u106 Z2272 106),Z3874,Z7428⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z7826 u64 64),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1329,(R u53 Z2732 53),(R (R (R (R Z5240 u32 32) u87 87) u96 96) u112 112)⟩,⟨Z387,(R (R (R Z1602 u91 91) u96 96) u127 127),Z3093,(R Z5691 u112 112)⟩,⟨Z665,(R u120 Z2068 120),Z3505,(R (R Z7081 u64 64) u74 74)⟩,⟨(R Z914 u66 66),Z2352,(R Z4380 u103 103),Z7502⟩⟩,⟨⟨(R u4 Z158 4),(R Z1415 u32 32),(R u57 Z2918 57),(R (R (R Z5341 u32 32) u96 96) u103 103)⟩,⟨Z515,Z1765,(R Z3181 u64 64),(R (R Z6900 u64 64) u74 74)⟩,⟨Z719,(R u106 Z2176 106),Z3620,Z7193⟩,⟨(R u4 Z986 4),(R u47 Z2406 47),(R Z4797 u78 78),(R Z7622 u64 64)⟩⟩,⟨⟨(R (R u70 (R Z275 u66 66) 70) u78 78),Z1476,(R u57 Z2953 57),(R (R Z5519 u32 32) u96 96)⟩,⟨(R u4 Z560 4),(R u4 Z1834 4),Z3352,Z6937⟩,⟨Z748,Z2224,Z3732,Z7296⟩,⟨(R u53 Z1038 53),(R u47 Z2455 47),(R Z4868 u78 78),(R Z7672 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z7747 u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u121 Z1271 121),(R Z2635 u55 55),(R (R Z5118 u32 32) u96 96)⟩,⟨(R u4 Z352 4),Z1544,(R Z3074 u64 64),(R (R Z5630 u32 32) u96 96)⟩,⟨Z640,(R u70 Z1965 70),Z3441,Z7022⟩,⟨(R u65 Z851 65),(R Z2293 u112 112),Z3881,Z7439⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R Z1339 u74 74),(R u53 Z2761 53),(R (R (R Z5245 u32 32) u87 87) u96 96)⟩,⟨(R u65 Z424 65),(R u65 Z1689 65),Z3098,(R (R Z5731 u103 103) u127 127)⟩,⟨Z706,(R u121 (R u106 Z2112 106) 121),Z3548,(R Z7124 u74 74)⟩,⟨Z940,Z2362,(R (R (R Z4444 u32 32) u96 96) u112 112),(R Z7530 u64 64)⟩⟩,⟨⟨(R u68 Z169 68),Z1436,(R u57 Z2929 57),(R (R (R Z5351 u32 32) u96 96) u127 127)⟩,⟨Z526,Z1790,Z3200,Z6906⟩,⟨(R u47 Z723 47),(R u106 (R Z2186 u74 74) 106),Z3641,(R Z7237 u64 64)⟩,⟨(R u68 Z999 68),(R u47 Z2410 47),(R (R (R Z4813 u32 32) u78 78) u96 96),Z7643⟩⟩,⟨⟨(R (R u70 (R Z280 u66 66) 70) u78 78),(R (R Z1498 u85 85) u125 125),(R u121 Z2976 121),(R (R Z5571 u112 112) u127 127)⟩,⟨(R u4 Z566 4),(R u68 Z1848 68),Z3359,(R Z6945 u64 64)⟩,⟨(R Z756 u111 111),(R Z2236 u111 111),Z3794,(R Z7306 u64 64)⟩,⟨(R u70 Z1116 70),(R u47 Z2461 47),(R (R Z4903 u78 78) u127 127),(R Z7687 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7765 u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1288,(R Z2689 u56 56),(R (R (R Z5126 u32 32) u96 96) u127 127)⟩,⟨(R u68 Z366 68),(R (R Z1552 u78 78) u96 96),Z3085,(R (R (R Z5636 u32 32) u96 96) u112 112)⟩,⟨(R Z650 u78 78),Z1984,Z3470,(R Z7038 u74 74)⟩,⟨Z887,Z2328,Z3886,(R Z7452 u64 64)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z1349,(R u120 (R u119 Z2892 119) 120),(R (R (R Z5263 u87 87) u103 103) u115 115)⟩,⟨(R u65 Z431 65),(R Z1734 u42 42),Z3102,(R Z5795 u127 127)⟩,⟨Z711,(R u121 Z2121 121),Z3583,(R (R Z7144 u64 64) u74 74)⟩,⟨(R (R (R Z969 u87 87) u91 91) u115 115),(R u106 Z2379 106),(R (R Z4528 u103 103) u112 112),(R Z7577 u64 64)⟩⟩,⟨⟨(R u68 Z173 68),(R Z1444 u91 91),(R u121 Z2937 121),(R (R (R (R Z5432 u32 32) u91 91) u96 96) u103 103)⟩,⟨(R Z544 u91 91),(R (R Z1816 u103 103) u115 115),(R (R Z3209 u118 118) u125 125),Z6917⟩,⟨Z733,Z2193,Z3651,(R Z7256 u64 64)⟩,⟨(R u68 Z1008 68),(R u47 Z2414 47),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z7647⟩⟩,⟨⟨Z303,Z1506,(R u121 (R u106 Z2980 106) 121),(R (R (R Z5597 u32 32) u96 96) u127 127)⟩,⟨(R u68 Z589 68),(R u68 Z1857 68),Z3390,Z6972⟩,⟨(R Z779 u32 32),(R Z2241 u111 111),Z3830,(R Z7352 u64 64)⟩,⟨Z1135,Z2469,(R Z5003 u103 103),Z7701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z7726 u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1207 u32 32) u56 56),Z2576,(R Z5028 u127 127)⟩,⟨(R (R Z332 u87 87) u103 103),Z1517,(R u57 Z3003 57),(R (R (R Z5606 u32 32) u96 96) u103 103)⟩,⟨Z602,(R u68 Z1864 68),Z3420,(R Z6991 u64 64)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z2267,Z3866,(R Z7422 u64 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z7802 u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1315,(R u120 Z2709 120),(R (R (R Z5222 u32 32) u87 87) u96 96)⟩,⟨(R u68 Z377 68),Z1569,Z3090,(R (R (R Z5651 u32 32) u96 96) u127 127)⟩,⟨Z659,(R Z2053 u56 56),Z3495,(R (R Z7067 u64 64) u74 74)⟩,⟨Z908,(R (R (R Z2347 u101 101) u111 111) u125 125),Z4303,(R Z7482 u64 64)⟩⟩,⟨⟨(R u4 Z155 4),Z1394,(R u120 Z2903 120),(R (R Z5327 u32 32) u96 96)⟩,⟨(R Z466 u42 42),Z1744,(R u57 (R u53 Z3123 53) 57),(R Z5837 u127 127)⟩,⟨Z716,(R u106 Z2167 106),Z3594,(R Z7187 u64 64)⟩,⟨(R u4 Z980 4),(R u47 Z2403 47),(R Z4766 u78 78),Z7599⟩⟩,⟨⟨(R u70 (R u65 Z206 65) 70),Z1472,(R u57 Z2948 57),(R Z5486 u91 91)⟩,⟨(R u4 Z554 4),(R u4 Z1828 4),Z3331,Z6934⟩,⟨Z742,Z2217,Z3726,(R Z7282 u64 64)⟩,⟨(R u68 Z1016 68),(R u47 Z2420 47),(R (R (R (R Z4837 u32 32) u78 78) u96 96) u127 127),Z7655⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z7736,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u57 Z1248 57),(R (R Z2608 u113 113) u118 118),(R (R (R Z5060 u32 32) u87 87) u96 96)⟩,⟨(R u4 Z340 4),Z1531,(R u121 Z3028 121),(R (R (R Z5624 u32 32) u96 96) u127 127)⟩,⟨Z637,(R Z1948 u6 6),Z3427,Z7004⟩,⟨(R u1 Z814 1),Z2276,Z3875,(R Z7433 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z7836 u64 64),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R Z1335 u74 74),(R (R u53 Z2736 53) u55 55),(R (R (R Z5241 u32 32) u87 87) u96 96)⟩,⟨(R u1 Z389 1),(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127),Z3094,(R Z5717 u103 103)⟩,⟨Z668,(R u120 Z2072 120),Z3543,(R (R Z7106 u64 64) u74 74)⟩,⟨Z926,Z2356,(R Z4396 u112 112),Z7510⟩⟩,⟨⟨(R u68 Z160 68),(R Z1419 u32 32),(R u57 Z2920 57),(R (R Z5344 u32 32) u96 96)⟩,⟨Z517,Z1787,(R Z3182 u64 64),Z6901⟩,⟨(R u47 Z720 47),(R u106 Z2179 106),Z3632,(R Z7201 u64 64)⟩,⟨(R u4 Z987 4),(R u47 Z2407 47),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z7633⟩⟩,⟨⟨(R (R u70 (R Z276 u66 66) 70) u78 78),Z1479,(R u121 Z2973 121),(R (R (R Z5520 u32 32) u96 96) u127 127)⟩,⟨(R u4 Z561 4),(R u4 Z1836 4),Z3353,Z6940⟩,⟨(R Z753 u111 111),Z2225,Z3750,Z7297⟩,⟨Z1076,(R u47 Z2456 47),(R Z4874 u78 78),(R Z7677 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z7753 u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u121 Z1279 121),Z2666,(R (R Z5119 u32 32) u96 96)⟩,⟨(R u4 Z353 4),(R (R Z1547 u78 78) u96 96),(R Z3075 u64 64),(R (R (R Z5631 u32 32) u96 96) u127 127)⟩,⟨Z641,(R u70 Z1968 70),Z3445,(R Z7026 u64 64)⟩,⟨(R (R Z859 u85 85) u113 113),Z2295,Z3882,Z7440⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R Z1340 u74 74),(R u53 Z2762 53),(R (R (R (R Z5246 u32 32) u87 87) u96 96) u127 127)⟩,⟨(R u65 Z427 65),(R u65 Z1700 65),Z3099,(R (R (R Z5737 u103 103) u112 112) u127 127)⟩,⟨Z707,(R u121 (R u106 Z2115 106) 121),Z3566,(R (R Z7127 u64 64) u74 74)⟩,⟨(R (R Z966 u87 87) u115 115),Z2363,(R (R (R Z4449 u32 32) u96 96) u115 115),Z7567⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z1441 u91 91) u96 96),(R u121 Z2930 121),Z5405⟩,⟨Z532,(R Z1813 u103 103),(R (R Z3205 u118 118) u125 125),Z6907⟩,⟨(R u47 Z724 47),(R u106 (R Z2187 u74 74) 106),Z3642,Z7239⟩,⟨(R u68 Z1002 68),(R u47 Z2411 47),(R (R Z4825 u78 78) u127 127),Z7644⟩⟩,⟨⟨Z281,(R (R Z1499 u85 85) u125 125),(R u121 Z2977 121),(R Z5586 u127 127)⟩,⟨(R u68 Z577 68),(R u68 Z1851 68),Z3382,(R Z6958 u64 64)⟩,⟨(R Z757 u111 111),(R Z2237 u111 111),Z3799,Z7333⟩,⟨(R u70 Z1119 70),(R u47 Z2463 47),(R (R (R Z4980 u32 32) u96 96) u103 103),(R Z7696 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7768 u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1300,(R Z2691 u56 56),(R (R (R Z5195 u32 32) u87 87) u96 96)⟩,⟨(R u68 Z367 68),Z1553,Z3086,(R (R (R (R Z5637 u32 32) u96 96) u112 112) u127 127)⟩,⟨Z653,(R u47 Z1986 47),Z3471,(R Z7042 u74 74)⟩,⟨Z888,(R (R (R Z2342 u101 101) u111 111) u125 125),(R (R Z4072 u32 32) u96 96),Z7455⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z1358,(R u120 (R u119 Z2893 119) 120),(R (R (R Z5267 u87 87) u103 103) u127 127)⟩,⟨(R Z436 u74 74),Z1735,Z3103,(R (R Z5801 u112 112) u127 127)⟩,⟨(R u47 Z712 47),(R u121 Z2123 121),Z3586,(R (R Z7151 u64 64) u74 74)⟩,⟨Z970,(R u106 Z2380 106),(R Z4544 u103 103),Z7586⟩⟩,⟨⟨(R u68 (R Z174 u66 66) 68),(R (R Z1445 u91 91) u96 96),(R u121 Z2938 121),(R (R (R Z5435 u32 32) u91 91) u96 96)⟩,⟨(R Z545 u91 91),Z1818,(R (R Z3233 u55 55) u64 64),Z6921⟩,⟨Z734,(R u47 Z2194 47),Z3675,Z7259⟩,⟨(R u68 Z1010 68),(R u47 Z2415 47),(R (R (R Z4832 u32 32) u78 78) u96 96),Z7648⟩⟩,⟨⟨Z306,Z1507,(R u121 Z2981 121),(R (R (R Z5599 u32 32) u96 96) u103 103)⟩,⟨(R u68 Z590 68),(R u68 Z1859 68),Z3412,Z6973⟩,⟨Z780,Z2242,Z3837,Z7353⟩,⟨Z1137,Z2472,(R (R Z5005 u103 103) u112 112),(R Z7704 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7729 u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1208 u32 32) u56 56),Z2601,(R Z5029 u112 112)⟩,⟨(R (R Z333 u87 87) u103 103),Z1518,(R u57 Z3010 57),(R (R (R (R Z5607 u32 32) u96 96) u103 103) u127 127)⟩,⟨Z609,(R u53 Z1874 53),Z3422,Z6992⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z2268 u42 42),Z3868,Z7424⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z7811 u64 64),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1316,(R Z2716 u115 115),(R (R (R Z5238 u32 32) u87 87) u96 96)⟩,⟨(R u68 Z378 68),Z1571,Z3091,(R (R (R Z5652 u32 32) u96 96) u127 127)⟩,⟨Z662,(R Z2055 u56 56),Z3501,(R Z7071 u74 74)⟩,⟨(R Z911 u66 66),Z2348,(R (R Z4328 u91 91) u103 103),(R Z7485 u64 64)⟩⟩,⟨⟨(R u4 Z156 4),Z1396,(R u120 (R Z2911 u118 118) 120),Z5332⟩,⟨Z493,(R u106 Z1755 106),(R Z3179 u64 64),(R (R Z5852 u112 112) u127 127)⟩,⟨Z717,(R u106 Z2173 106),Z3596,Z7191⟩,⟨(R u4 Z982 4),(R u47 Z2404 47),(R (R (R (R Z4771 u32 32) u78 78) u87 87) u96 96),Z7600⟩⟩,⟨⟨(R u65 Z212 65),Z1473,(R u57 Z2950 57),(R (R (R Z5493 u91 91) u112 112) u127 127)⟩,⟨(R u4 Z555 4),(R u4 Z1831 4),Z3339,Z6935⟩,⟨Z743,Z2219,Z3727,(R Z7286 u64 64)⟩,⟨Z1018,(R u47 Z2421 47),(R (R Z4842 u78 78) u112 112),(R Z7659 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z7739,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u121 Z1268 121),(R (R Z2611 u113 113) u118 118),(R (R Z5075 u32 32) u96 96)⟩,⟨(R u4 Z341 4),Z1533,Z3052,(R (R (R Z5625 u32 32) u96 96) u112 112)⟩,⟨Z638,Z1961,Z3428,(R Z7008 u64 64)⟩,⟨(R u65 Z840 65),Z2278,Z3879,Z7435⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z7839 u64 64),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R Z1337 u74 74),(R u53 Z2758 53),(R (R (R (R Z5242 u32 32) u87 87) u96 96) u115 115)⟩,⟨(R u1 Z392 1),Z1659,Z3096,(R (R Z5718 u103 103) u112 112)⟩,⟨Z671,(R (R Z2078 u103 103) u112 112),Z3545,(R Z7108 u74 74)⟩,⟨Z935,Z2357,(R (R Z4440 u32 32) u96 96),(R Z7511 u64 64)⟩⟩,⟨⟨(R u68 Z161 68),(R Z1420 u32 32),(R u57 Z2922 57),(R (R (R Z5345 u32 32) u96 96) u112 112)⟩,⟨Z520,Z1788,Z3183,Z6902⟩,⟨(R u47 Z721 47),(R u106 (R Z2184 u74 74) 106),Z3633,(R Z7226 u64 64)⟩,⟨(R u4 Z989 4),(R u47 Z2408 47),(R (R Z4811 u78 78) u91 91),Z7641⟩⟩,⟨⟨(R u70 (R Z277 u66 66) 70),(R (R Z1495 u85 85) u125 125),(R u121 Z2974 121),(R (R Z5535 u103 103) u112 112)⟩,⟨(R u4 Z563 4),(R u4 Z1837 4),Z3355,Z6941⟩,⟨(R Z754 u111 111),Z2230,Z3756,Z7298⟩,⟨Z1113,(R u47 Z2458 47),(R (R (R Z4888 u78 78) u112 112) u127 127),(R Z7681 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7758 u64 64),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u121 Z1280 121),Z2668,(R (R (R Z5120 u32 32) u96 96) u112 112)⟩,⟨(R u70 (R u68 Z361 68) 70),(R (R Z1549 u78 78) u96 96),(R Z3077 u64 64),(R (R (R Z5632 u32 32) u96 96) u112 112)⟩,⟨(R Z646 u78 78),(R (R Z1971 u101 101) u118 118),Z3446,(R Z7030 u64 64)⟩,⟨Z879,(R u47 Z2299 47),Z3883,(R Z7443 u64 64)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),Z1346,(R u53 Z2763 53),(R (R Z5260 u87 87) u103 103)⟩,⟨(R u65 Z428 65),(R (R Z1706 u101 101) u113 113),Z3100,(R Z5789 u112 112)⟩,⟨(R u47 Z709 47),(R u121 (R u106 Z2117 106) 121),Z3575,(R Z7128 u74 74)⟩,⟨(R (R Z967 u91 91) u115 115),Z2364,(R (R (R Z4468 u32 32) u96 96) u127 127),Z7568⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z1442 u91 91) u96 96),(R u121 Z2933 121),(R Z5417 u127 127)⟩,⟨(R Z540 u91 91),(R (R Z1814 u103 103) u115 115),(R (R Z3206 u118 118) u125 125),Z6908⟩,⟨(R u47 Z725 47),(R u106 (R Z2188 u74 74) 106),Z3644,(R Z7247 u64 64)⟩,⟨(R u68 Z1004 68),(R u47 Z2412 47),(R (R (R (R Z4827 u32 32) u78 78) u96 96) u103 103),Z7645⟩⟩,⟨⟨Z290,Z1500,(R u121 (R u106 Z2978 106) 121),(R (R Z5589 u32 32) u96 96)⟩,⟨(R u68 Z580 68),(R u68 Z1853 68),Z3385,Z6961⟩,⟨Z758,(R Z2238 u111 111),Z3806,(R Z7342 u64 64)⟩,⟨(R (R Z1124 u85 85) u118 118),Z2465,(R (R (R Z4984 u32 32) u96 96) u112 112),Z7699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7782,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1302,(R Z2692 u56 56),(R (R (R (R Z5209 u32 32) u87 87) u91 91) u96 96)⟩,⟨(R u70 (R u68 Z371 68) 70),Z1564,Z3087,(R (R Z5641 u32 32) u96 96)⟩,⟨Z655,(R u47 Z1995 47),Z3472,(R Z7044 u74 74)⟩,⟨Z892,(R (R Z2344 u111 111) u125 125),(R Z4080 u103 103),Z7456⟩⟩,⟨⟨(R u4 Z152 4),Z1363,(R u120 (R u119 Z2894 119) 120),(R (R Z5285 u87 87) u112 112)⟩,⟨Z461,(R Z1736 u42 42),Z3104,(R Z5821 u112 112)⟩,⟨Z713,(R u121 Z2125 121),Z3589,(R (R Z7162 u64 64) u74 74)⟩,⟨(R u4 Z973 4),(R u106 Z2391 106),(R (R (R Z4738 u32 32) u78 78) u96 96),(R Z7587 u64 64)⟩⟩,⟨⟨Z175,Z1447,(R u121 Z2944 121),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112)⟩,⟨Z546,(R u4 Z1822 4),(R u120 Z3301 120),Z6922⟩,⟨Z736,(R u47 Z2196 47),Z3691,Z7260⟩,⟨(R u68 Z1012 68),(R u47 Z2417 47),(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115),Z7650⟩⟩,⟨⟨Z307,Z1508,(R u121 (R u106 Z2982 106) 121),(R (R (R Z5600 u32 32) u96 96) u103 103)⟩,⟨(R u68 Z592 68),(R u68 Z1860 68),Z3413,Z6976⟩,⟨(R Z783 u32 32),Z2248,Z3854,(R Z7361 u64 64)⟩,⟨Z1146,(R u57 (R u53 Z2512 53) 57),(R (R Z5011 u103 103) u127 127),(R Z7717 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15516 ok15516)
