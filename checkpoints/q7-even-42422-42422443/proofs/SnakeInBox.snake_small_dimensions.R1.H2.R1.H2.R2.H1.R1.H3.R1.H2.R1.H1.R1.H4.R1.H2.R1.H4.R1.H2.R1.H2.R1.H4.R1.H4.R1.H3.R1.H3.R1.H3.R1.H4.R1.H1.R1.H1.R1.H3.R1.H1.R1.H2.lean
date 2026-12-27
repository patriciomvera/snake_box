import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s31245 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3326265) (lf 8560280138883256778800) (lf 90119)) (node (lf 96218610196643) (lf 8264979109117012951084) (lf 96218610196643) (lf 96218610196643)) (node (lf 47834058006599) (lf 639588117061419020) (lf 47834058006599) (lf 47834058006599)) (node (lf 1013431976714698912) (lf 8117504222524730900500) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1646737) (lf 3359091) (lf 8560262135479863541828) (lf 1646737)) (node (lf 130303739076749) (lf 9371864822732938641460) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 8560117989505461846028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958059) (lf 8191201127926667378710) (lf 1958059) (lf 1958059))) (node (node (lf 1204243) (lf 1008906381149601846) (lf 1204243) (lf 1204243)) (node (lf 33538930286613) (lf 102262098411578) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098999269854691476) (lf 720654009865863182) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8121131109) (lf 122056126218302) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537319477261) (lf 139646433427463) (lf 33537319477261) (lf 33537319477261)) (node (lf 1414163272303001642) (lf 1026943867859796064) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6510321755) (lf 675621312126959636) (lf 6510321755) (lf 6510321755)) (node (lf 3383707) (lf 8560118002699601379364) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335431) (lf 3260743) (lf 8191246182614638837816) (lf 1335431)) (node (lf 3825606697) (lf 1026915280557473836) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 7969660049559096819724) (lf 5973286981) (lf 5973286981)) (node (lf 134705812644037) (lf 972862191974416406) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1155085) (lf 3506557) (lf 8560289168072744091736) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 98963563528244) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434573) (lf 8191291194421656813580) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315497005) (lf 8560226081394077073430) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182836929063844724740) (lf 112157702848519) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322458773) (lf 1008918474234003532) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653084887) (lf 8191102044336818536462) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798647) (lf 738678303980027936) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375530511) (lf 1008905279020367900) (lf 6375530511) (lf 6375530511)) (node (lf 4094124061) (lf 1044959917515800588) (lf 4094124061) (lf 4094124061)) (node (lf 53332690034775) (lf 1044919785878257684) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293461) (lf 6936804525309719674918) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1613957) (lf 3211609) (lf 999902477678002236) (lf 1613957)) (node (lf 3959791659) (lf 837765195719196718) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 84671791087628) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 8117306065240637866006) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5301739535) (lf 139646903238684) (lf 5301739535) (lf 5301739535)) (node (lf 1450033) (lf 1144014369366589494) (lf 1450033) (lf 1450033)) (node (lf 123159329734800) (lf 7969660050658608447502) (lf 123159329734800) (lf 123159329734800)) (node (lf 62129856716849) (lf 999887088542007328) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 963870385950048390) (lf 117656804786262) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93696104730988573316399126) (lf 119854821228622) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348761) (lf 7674692289463813898254) (lf 53332287348761) (lf 53332287348761)) (node (lf 893021) (lf 8560118000500578123808) (lf 893021) (lf 893021))) (node (node (lf 3422855203) (lf 112157702848540) (lf 3422855203) (lf 3422855203)) (node (lf 8523341883) (lf 138003474497628) (lf 8523341883) (lf 8523341883)) (node (lf 123710025195735) (lf 6789149498030877360148) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195173) (lf 8191327237512327004198) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335889) (lf 3424613) (lf 990900775847247934) (lf 335889)) (node (lf 26941055082509) (lf 95665028644910) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 8117306059743079727116) (lf 59928551661581) (lf 59928551661581)) (node (lf 893003) (lf 8191147084731138834454) (lf 893003) (lf 893003))) (node (node (lf 3288473613) (lf 95665028186117) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 1144014369366933558) (lf 1466419) (lf 1466419)) (node (lf 14832836819) (lf 8559964868217642598414) (lf 14832836819) (lf 14832836819)) (node (lf 13651122103079349665842) (lf 972878684917268536) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12416393365) (lf 125353251962980) (lf 12416393365) (lf 12416393365)) (node (lf 11511308765289750364200) (lf 1008923971792142422) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1558297154291458130) (lf 8117459183229922230286) (lf 1558297154291458130) (lf 1558297154291458130)) (node (lf 8523817073) (lf 8560226086891635212320) (lf 8523817073) (lf 8523817073))) (node (node (lf 125905692565667) (lf 123153356161052) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 1044959920468590648) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 8560117993903508357140) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211569) (lf 8560136023695180660784) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155659) (lf 3473723) (lf 7969840217733447778360) (lf 155659)) (node (lf 783718705347707014) (lf 963864884029276204) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98531217821735768226848774) (lf 8117206980551277395980) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 843875) (lf 8560262109091584475156) (lf 843875) (lf 843875))) (node (node (lf 7379454317793767374980) (lf 3506547) (lf 8117540278809540624454) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 963869283820683316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784583) (lf 8191201122429109239820) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056363) (lf 936831191234363414) (lf 2056363) (lf 2056363))) (node (node (lf 12013707411) (lf 100063074762759) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 1144016568390189114) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 8117288046444081840142) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 972886381498662982) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129237020685) (lf 94563234840604) (lf 51129237020685) (lf 51129237020685)) (node (lf 102816351084699) (lf 123153356292192) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869853) (lf 8191029990041315360788) (lf 6241869853) (lf 6241869853)) (node (lf 3260681) (lf 8560136017098110894116) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3408207) (lf 8560226100085774745656) (lf 1597579)) (node (lf 11879653543) (lf 1144008871808729132) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 5903633720499123699724) (lf 7047159881) (lf 7047159881)) (node (lf 9003074085041039229124) (lf 6125039690877872898070) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318524510375) (lf 1144013269855240244) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192783) (lf 8191345237617185357836) (lf 62128917192783) (lf 62128917192783)) (node (lf 130307430383788) (lf 8560280124589605617686) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 810731505810817156) (lf 119855827861582) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 1026932873280389196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 792711603903922190) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577650871) (lf 747685503234785312) (lf 16577650871) (lf 16577650871))) (node (node (lf 1288081174635479062) (lf 837769590141796380) (lf 1288081174635479062) (lf 1288081174635479062)) (node (lf 4094009373) (lf 1022407285433204758) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 720657308400746516) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 8117396146029278461990) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3342681) (lf 8191246184813662093372) (lf 319495)) (node (lf 11745468587) (lf 1008901980485697582) (lf 11745468587) (lf 11745468587)) (node (lf 6107553867) (lf 999883789067599884) (lf 6107553867) (lf 6107553867)) (node (lf 66527500754985) (lf 6936723451720333836310) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81605370723237347941498886) (lf 918828887084204039) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695688721) (lf 963870383869182006) (lf 62125695688721) (lf 62125695688721)) (node (lf 6107619411) (lf 693636815516778510) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 792724804217471014) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893719) (lf 119855693824090) (lf 5972893719) (lf 5972893719)) (node (lf 135802102669479) (lf 123153356161102) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900403601495359512) (lf 8560136005003482988558) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2089087) (lf 8191201133424225517600) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 7516831772) (lf 11476983971) (lf 11476983971)) (node (lf 12685090993) (lf 1044959918857977888) (lf 12685090993) (lf 12685090993)) (node (lf 1144037465621479638) (lf 792714902438805524) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3162407) (lf 7305739412282139934768) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598057) (lf 3424615) (lf 999913472794427454) (lf 598057)) (node (lf 90673421238059478307651620) (lf 1144009971320422446) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082829) (lf 6936768482219049484300) (lf 114912724082829) (lf 114912724082829)) (node (lf 811083) (lf 7305739397988488773654) (lf 811083) (lf 811083))) (node (node (lf 5436219409) (lf 95666572296238) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 918836586618650682) (lf 12282405043) (lf 12282405043)) (node (lf 14832787605) (lf 846761401870942222) (lf 14832787605) (lf 14832787605)) (node (lf 2007219) (lf 103364428283964) (lf 2007219) (lf 2007219))) (node (node (lf 14564139161) (lf 9060614246) (lf 14564139161) (lf 14564139161)) (node (lf 12416639157) (lf 117655798153302) (lf 12416639157) (lf 12416639157)) (node (lf 122610379350227) (lf 8191291195521168441358) (lf 122610379350227) (lf 122610379350227)) (node (lf 991329) (lf 8560280130087163756576) (lf 991329) (lf 991329))) (node (node (lf 125906229502117) (lf 8053899292) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953832472922519257092) (lf 1044959921273897028) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123710025212113) (lf 8117414150532183326740) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424565) (lf 999895880608235568) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 936849882932035640) (lf 548899)) (node (lf 1384489) (lf 8265105209906579554348) (lf 1384489) (lf 1384489)) (node (lf 117661167575174) (lf 6051198665889813790732) (lf 117661167575174) (lf 117661167575174)) (node (lf 1859747) (lf 720660612841209878) (lf 1859747) (lf 1859747))) (node (node (lf 11476770955) (lf 3449251) (lf 8560289158177139441734) (lf 11476770955)) (node (lf 1433647) (lf 9371927873127721943092) (lf 1433647) (lf 1433647)) (node (lf 52232104501263) (lf 999876089398935564) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584194661) (lf 1044917583901868054) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161207443) (lf 100063611633671) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 112158239735884) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 738668408375377934) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 999913476821074000) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020239958028) (lf 94564845453340) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 9224218816401005428890) (lf 1144039658134224996) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241755165) (lf 792718206745051156) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 8117540260117842952228) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 8191345261806441168952) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 810743597954924590) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 7674521151578461880332) (lf 15638012103) (lf 15638012103)) (node (lf 9003074083391570215076) (lf 7305631311597431685142) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552868493) (lf 3539327) (lf 112711552868493) (lf 112711552868493)) (node (lf 96218744414351) (lf 9371783759039157452854) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553310987325458780586000) (lf 693635716005134350) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584210991) (lf 828750302701617184) (lf 7584210991) (lf 7584210991))) (node (node (lf 5838921751) (lf 9060614222) (lf 5838921751) (lf 5838921751)) (node (lf 34638441930791) (lf 1144026463994773580) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 8560081961807954444302) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8120901689) (lf 7305703374689027883040) (lf 8120901689) (lf 8120901689))) (node (node (lf 2214830105) (lf 963872580610506780) (lf 2214830105) (lf 2214830105)) (node (lf 103916399665325) (lf 1130525562327777302) (lf 103916399665325) (lf 103916399665325)) (node (lf 6376087639) (lf 8117288049742616723476) (lf 6376087639) (lf 6376087639)) (node (lf 3522845) (lf 8560136018197622521894) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1368199) (lf 3473755) (lf 8117540273311982485564) (lf 1368199)) (node (lf 11745452195) (lf 8265105211006091182126) (lf 11745452195) (lf 11745452195)) (node (lf 13758980235) (lf 6936696424625011425292) (lf 13758980235) (lf 13758980235)) (node (lf 15638233288) (lf 8117315072439892623382) (lf 15638233288) (lf 15638233288))) (node (node (lf 95667176464518) (lf 94565516541959) (lf 95667176464518) (lf 95667176464518)) (node (lf 11216124826914795094032) (lf 1008906380142968886) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1794259) (lf 6789077437138304417806) (lf 1794259) (lf 1794259)) (node (lf 958547) (lf 846773497304154160) (lf 958547) (lf 958547))) (node (node (lf 3825475609) (lf 123154228707424) (lf 3825475609) (lf 3825475609)) (node (lf 1107986675685277846) (lf 8053899342) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14564384921) (lf 990869989521604622) (lf 14564384921) (lf 14564384921)) (node (lf 1148555360443678942) (lf 936836688792502304) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 55528894275619) (lf 117655261069340) (lf 55528894275619) (lf 55528894275619)) (node (lf 12617973936) (lf 1022424878559035428) (lf 12617973936) (lf 12617973936)) (node (lf 1843297) (lf 8191147083631627206676) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 8560118009296671146032) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384583) (lf 3359083) (lf 1044953867785797694) (lf 1384583)) (node (lf 97318390292645) (lf 8264979113515059462196) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 8191147079233580695564) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958125) (lf 8191183113528157863958) (lf 1958125) (lf 1958125))) (node (node (lf 14026940559) (lf 98964972961844) (lf 14026940559) (lf 14026940559)) (node (lf 12550856883) (lf 963872582355566650) (lf 12550856883) (lf 12550856883)) (node (lf 16443449541) (lf 936833394418515982) (lf 16443449541) (lf 16443449541)) (node (lf 2023603) (lf 972880883940524092) (lf 2023603) (lf 2023603))) (node (node (lf 119857170497674) (lf 8053981191) (lf 119857170497674) (lf 119857170497674)) (node (lf 12416622745) (lf 1008926171352268890) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066907) (lf 8191345238716696985614) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162371) (lf 6936768495413189017636) (lf 3162371) (lf 3162371))) (node (node (lf 8412526040113556504708) (lf 7895990184446622285868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758931139) (lf 1044959922884509788) (lf 13758931139) (lf 13758931139)) (node (lf 123710025113761) (lf 936830091722735636) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473719) (lf 8117459201921619902512) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1044936275599540280) (lf 1335429)) (node (lf 7046766631) (lf 981879284283686956) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 666609714825691148) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076773038304280612) (lf 84672462176278) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624270987) (lf 3391869) (lf 8191345275000580702288) (lf 13624270987)) (node (lf 34637770743847) (lf 1026919677932896308) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929432590) (lf 8117459182130410602508) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 893029) (lf 8117459187627968741398) (lf 893029) (lf 893029))) (node (node (lf 1220629) (lf 102263507845178) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 8265123241897275113548) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215052822) (lf 6936723447322287325198) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800679) (lf 1044953871141371992) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228128783) (lf 819750793317302300) (lf 4228128783) (lf 4228128783)) (node (lf 33539064504349) (lf 8053981286) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832853197) (lf 936833394821169172) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 7674638259462424887334) (lf 3244303) (lf 3244303)))) (node (node (node (lf 565253) (lf 3424599) (lf 891816085010497596) (lf 565253)) (node (lf 15637881001) (lf 7896026214343152943150) (lf 15637881001) (lf 15637881001)) (node (lf 14564335817) (lf 747682209934393356) (lf 14564335817) (lf 14564335817)) (node (lf 108202919607636519910162470) (lf 8191075027137100775446) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 918828891447050372) (lf 94567060045852) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781442908838841073806) (lf 963870381587415094) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085556881) (lf 6789068429939049660430) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735119) (lf 891800697484918816) (lf 8523735119) (lf 8523735119))) (node (node (lf 819738705199775878) (lf 981902375571374166) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 93696104730989123407855654) (lf 117655261069390) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 7674674275065304383502) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056411) (lf 8560081971703559094304) (lf 2056411) (lf 2056411))) (node (node (lf 15100813465) (lf 1144016568389681180) (lf 15100813465) (lf 15100813465)) (node (lf 4228341815) (lf 16845586494) (lf 4228341815) (lf 4228341815)) (node (lf 69825364418639) (lf 7231862348601457147924) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522847) (lf 990883183661137958) (lf 3522847) (lf 3522847)))) (node (node (node (lf 204807) (lf 3318163) (lf 8560280145480326545468) (lf 204807)) (node (lf 12550758539) (lf 981880384332185646) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140421) (lf 7969714092754625363980) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638003880) (lf 6936768487716607623190) (lf 15638003880) (lf 15638003880))) (node (node (lf 2214731791) (lf 95666571952174) (lf 2214731791) (lf 2214731791)) (node (lf 11879702673) (lf 100063075156022) (lf 11879702673) (lf 11879702673)) (node (lf 14430134467) (lf 7674521152677973508110) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 999895884635029552) (lf 974899) (lf 974899))) (node (node (lf 10805780631) (lf 123153356161031) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 981902374027870294) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 7674728318260832927758) (lf 15101272217) (lf 15101272217)) (node (lf 1148555360443678942) (lf 8117459193125526880288) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88255274378863047984037892) (lf 119854284357660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103366442483872) (lf 1130506872374657072) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510321753) (lf 7674674278363839266836) (lf 6510321753) (lf 6510321753)) (node (lf 3457327) (lf 7674692308155511570480) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384581) (lf 3506539) (lf 8191246189211708604484) (lf 1384581)) (node (lf 97318390243469) (lf 918833285265195060) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 7674674273965792755724) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941675) (lf 7305757412386998288406) (lf 1941675) (lf 1941675))) (node (node (lf 11879587985) (lf 1144013270459334708) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 1008908578629353530) (lf 12550824083) (lf 12550824083)) (node (lf 14832672917) (lf 1044919785475604494) (lf 14832672917) (lf 14832672917)) (node (lf 1728691) (lf 108861986488382) (lf 1728691) (lf 1728691))) (node (node (lf 981886983751221386) (lf 139646433361927) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 34638576115755) (lf 119854821408858) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956933029609626) (lf 6051207677487115059220) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3449251) (lf 8560081973902582349860) (lf 3449251) (lf 3449251))) (node (node (lf 56628003266595) (lf 810742498980167724) (lf 56628003266595) (lf 56628003266595)) (node (lf 15369576645) (lf 5903597691702104670220) (lf 15369576645) (lf 15369576645)) (node (lf 123709622460577) (lf 1044916484390240276) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211577) (lf 8560226095687728234544) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 8560289146082511536176) (lf 155655)) (node (lf 100617059377319) (lf 837764096207568940) (lf 100617059377319) (lf 100617059377319)) (node (lf 56630687899719) (lf 7305550241306580729868) (lf 56630687899719) (lf 56630687899719)) (node (lf 1013431976446263456) (lf 8560226080294565445652) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1384601) (lf 3391859) (lf 8191345268403510935620) (lf 1384601)) (node (lf 130304812884109) (lf 1008905279020580916) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 846753699920838668) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859787) (lf 8560136009401529499670) (lf 1859787) (lf 1859787))) (node (node (lf 1543675923) (lf 100064618659894) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 102262635282490) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098997070428668052) (lf 7305631307199385174030) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8121131061) (lf 127553684439102) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129505521677) (lf 139647037456504) (lf 51129505521677) (lf 51129505521677)) (node (lf 1414164371814629418) (lf 1026943868396666976) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332555816989) (lf 7674521155976508391444) (lf 53332555816989) (lf 53332555816989)) (node (lf 3178761) (lf 846766894060372004) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3457357) (lf 8560181064089500958776) (lf 1597575)) (node (lf 7046832169) (lf 9371972904725949218860) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 8117234002149041668108) (lf 7047028805) (lf 7047028805)) (node (lf 134705812644005) (lf 990876590483931158) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 24740957921293) (lf 3539325) (lf 8560289170271767347292) (lf 24740957921293)) (node (lf 91277957880799342247591950) (lf 98964100399156) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535523155985) (lf 8560226075896518934540) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906676941) (lf 8117540252421261557782) (lf 15906676941) (lf 15906676941))) (node (node (lf 10182836931263069331460) (lf 112159246647372) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 6936804533563976614036) (lf 1008918474770874444) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881943) (lf 8560036925811680657422) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 7305649331493499338784) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375858199) (lf 98963563118620) (lf 6375858199) (lf 6375858199)) (node (lf 33538661785629) (lf 990869989991612430) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690034767) (lf 6493974571253223391252) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326229) (lf 828753595062485030) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3227993) (lf 1044938474622795836) (lf 1105927)) (node (lf 3959808043) (lf 837765196256067630) (lf 3959808043) (lf 3959808043)) (node (lf 5302231115) (lf 936833394284298252) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642343) (lf 8191093041535610290198) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 43433863553039) (lf 783720902088310828) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189365777) (lf 8265105215404137693238) (lf 26941189365777) (lf 26941189365777)) (node (lf 123159329702032) (lf 8117234003248553295886) (lf 123159329702032) (lf 123159329702032)) (node (lf 7584194609) (lf 1044923084815794208) (lf 7584194609) (lf 7584194609))) (node (node (lf 1253401) (lf 117656804851798) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 1144034160575987790) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449987498056) (lf 7969840194643703595022) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 892989) (lf 846764695037116448) (lf 892989) (lf 892989))) (node (node (lf 11208532131) (lf 112158239719452) (lf 11208532131) (lf 11208532131)) (node (lf 4228309039) (lf 122056126259294) (lf 4228309039) (lf 4228309039)) (node (lf 140202833862875) (lf 747678906165018644) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227941) (lf 8560262118987189125158) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598033) (lf 3457381) (lf 999907975236206654) (lf 598033)) (node (lf 33538393350157) (lf 95665565515822) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947140) (lf 6936723446222775697420) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 892971) (lf 8560081966206000955414) (lf 892971) (lf 892971))) (node (node (lf 5435957261) (lf 95666438012974) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 918836583800078394) (lf 3691421747) (lf 3691421747)) (node (lf 14564352197) (lf 720660612304338958) (lf 14564352197) (lf 14564352197)) (node (lf 2023669) (lf 990893083426783288) (lf 2023669) (lf 2023669))) (node (node (lf 14563877013) (lf 125351842578439) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289750364184) (lf 1008923972329013334) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1558297154291458122) (lf 8191246159524894654478) (lf 1558297154291458122) (lf 1558297154291458122)) (node (lf 8523817057) (lf 8117540257918819696672) (lf 8523817057) (lf 8523817057))) (node (node (lf 125906229436579) (lf 125351171489820) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 138001326260284) (lf 14161600707) (lf 14161600707)) (node (lf 6510288929) (lf 846758097967349780) (lf 6510288929) (lf 6510288929)) (node (lf 3244337) (lf 891809487940730928) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286731) (lf 3506491) (lf 8117414170323392626744) (lf 286731)) (node (lf 819747502366670982) (lf 94565516820524) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 963880284776317062) (lf 8190993956846249820172) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 811075) (lf 8191345242015231868948) (lf 811075) (lf 811075))) (node (node (lf 1006739467) (lf 3539315) (lf 8191327255104513048646) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 963869284357554228) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 8560136003903971360780) (lf 44535523106831) (lf 44535523106831)) (node (lf 1663147) (lf 972859988790198294) (lf 1663147) (lf 1663147))) (node (node (lf 14161191059) (lf 100064618741814) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 963882476215320652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587159) (lf 8191075022739054264334) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007269) (lf 990900780008177734) (lf 2007269) (lf 2007269))) (node (node (lf 51131384569877) (lf 963864884028997660) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126003273486450858) (lf 1144037459111051360) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 6510321741) (lf 8559964871516177481748) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 999889283538468900) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3440975) (lf 8117540271112959230008) (lf 1335443)) (node (lf 12416524455) (lf 1144008871808794668) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 6936651388628737638412) (lf 13490512069) (lf 13490512069)) (node (lf 9003074085041039229092) (lf 6493974572352735019030) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524510351) (lf 1144013269855305780) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412305) (lf 8560280119092047478796) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 8560289131788860375062) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 123154362794062) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 112157703061580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976631447) (lf 7674638246268285353998) (lf 122609976631447) (lf 122609976631447)) (node (lf 139654554370230) (lf 8117315077937450762272) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 1288081174635479054) (lf 100063074762780) (lf 1288081174635479054) (lf 1288081174635479054)) (node (lf 11658617006051033448476) (lf 1022418280549646358) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6510338127) (lf 7305631310497920057364) (lf 6510338127) (lf 6510338127)) (node (lf 3293463) (lf 8560118003799113007142) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3359067) (lf 8117504244514963456060) (lf 581639)) (node (lf 11611234467) (lf 95665028448302) (lf 11611234467) (lf 11611234467)) (node (lf 5302214667) (lf 1044919785341386764) (lf 5302214667) (lf 5302214667)) (node (lf 66528037642341) (lf 747680005676646422) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 783705509597364358) (lf 94567060324396) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11215841098488869093392) (lf 981884781841825846) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839151171) (lf 6051207674188580175886) (lf 5839151171) (lf 5839151171)) (node (lf 7583965233) (lf 91269800378406) (lf 7583965233) (lf 7583965233))) (node (node (lf 2214797333) (lf 119855828041818) (lf 2214797333) (lf 2214797333)) (node (lf 135802102669463) (lf 125351842578510) (lf 135802102669463) (lf 135802102669463)) (node (lf 103972048137830297584074776) (lf 882783596854099982) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523604031) (lf 8560136014899087638560) (lf 8523604031) (lf 8523604031))) (node (node (lf 12013854883) (lf 8053702684) (lf 12013854883) (lf 12013854883)) (node (lf 12685090977) (lf 1022408385884373028) (lf 12685090977) (lf 12685090977)) (node (lf 123160269373654) (lf 7674638249566820237332) (lf 123160269373654) (lf 123160269373654)) (node (lf 3309863) (lf 7674674293757002055728) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605869320014184452) (lf 3457383) (lf 1044949469739221054) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 819754095744565300) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793849485) (lf 7674638245168773726220) (lf 121509793849485) (lf 121509793849485)) (node (lf 811051) (lf 7674674279463350894614) (lf 811051) (lf 811051))) (node (node (lf 9731956877) (lf 1144009971790233646) (lf 9731956877) (lf 9731956877)) (node (lf 12550840499) (lf 1008908577555464250) (lf 12550840499) (lf 12550840499)) (node (lf 14832836805) (lf 84671925305358) (lf 14832836805) (lf 14832836805)) (node (lf 2056439) (lf 882808891392950332) (lf 2056439) (lf 2056439))) (node (node (lf 120409073868947) (lf 8926462054) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639145) (lf 1144031961552912470) (lf 12416639145) (lf 12416639145)) (node (lf 122610379350171) (lf 8560226076996030562318) (lf 122610379350171) (lf 122610379350171)) (node (lf 925793) (lf 6936723459416915230756) (lf 925793) (lf 925793))) (node (node (lf 6641602578041397330052) (lf 8053981212) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 1044959921408114758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212065) (lf 8191201126827155750932) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473717) (lf 1044931877553029168) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 972878680487870520) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 963864885103083564) (lf 2751782949) (lf 2751782949)) (node (lf 117661100425350) (lf 6493920523659648335884) (lf 117661100425350) (lf 117661100425350)) (node (lf 1876069) (lf 747682210605482006) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3187075) (lf 8117540284307098763344) (lf 13624254603)) (node (lf 34637904994343) (lf 1008905280094470196) (lf 34637904994343) (lf 34637904994343)) (node (lf 61028197523471) (lf 1044912086343729164) (lf 61028197523471) (lf 61028197523471)) (node (lf 925805) (lf 8117450180428713984022) (lf 925805) (lf 925805))) (node (node (lf 12013756563) (lf 1144014369836744758) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995733) (lf 1144026463994495052) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232641372183) (lf 7305649321597894688782) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 1044949473094860880) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214780943) (lf 94565516541980) (lf 2214780943) (lf 2214780943)) (node (lf 1126002723126591642) (lf 125352379547748) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12839366271999406604316) (lf 828747003764080660) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3260685) (lf 8560289139485441769508) (lf 3260685) (lf 3260685)))) (node (node (node (lf 106501) (lf 3293521) (lf 8560280143281303289912) (lf 106501)) (node (lf 15637749925) (lf 810743598491795502) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 8117243009348296425484) (lf 14027399365) (lf 14027399365)) (node (lf 57731273252903) (lf 7674566193072293806102) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 774698310208405636) (lf 3244417) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384938639) (lf 918834387058524214) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901350691461298454544) (lf 5903624714399380570126) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523735143) (lf 846764701211131936) (lf 8523735143) (lf 8523735143))) (node (node (lf 84023517546404981246148614) (lf 8926462030) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 1144026463994839116) (lf 34638441930775) (lf 34638441930775)) (node (lf 8191327264458147414166) (lf 6936804512115580141582) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66527500640313) (lf 7674638256163890004000) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214830097) (lf 1008908577555300380) (lf 2214830097) (lf 2214830097)) (node (lf 12685058221) (lf 1044959918186889238) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451407) (lf 8191075026037589147668) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408159) (lf 891803990382592038) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1630343) (lf 3490139) (lf 8191327249606954909756) (lf 1630343)) (node (lf 12550791339) (lf 963865985285799982) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 720652910354235404) (lf 14698504387) (lf 14698504387)) (node (lf 15638233256) (lf 8191102048734865047574) (lf 15638233256) (lf 15638233256))) (node (node (lf 95667109314694) (lf 94566053412871) (lf 95667109314694) (lf 95667109314694)) (node (lf 11216124826914660876304) (lf 9371954895824997842998) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728707) (lf 6936651389728249266190) (lf 1728707) (lf 1728707)) (node (lf 958515) (lf 96767358517296) (lf 958515) (lf 958515))) (node (node (lf 5972959257) (lf 123154362925152) (lf 5972959257) (lf 5972959257)) (node (lf 9076626847213796245654) (lf 8053981262) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509769) (lf 999877188910563342) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204511772910) (lf 990879885126254624) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 55528894308389) (lf 117655797940252) (lf 55528894308389) (lf 55528894308389)) (node (lf 12617973920) (lf 1044959919126413348) (lf 12617973920) (lf 12617973920)) (node (lf 53332690018385) (lf 8560081965106489327636) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359023) (lf 846773491130138672) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1646727) (lf 3391851) (lf 999920069864292414) (lf 1646727)) (node (lf 97318390292621) (lf 837768494254080052) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960662733) (lf 8560081960708442816524) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941731) (lf 8560117995003019984918) (lf 1941731) (lf 1941731))) (node (node (lf 10805715085) (lf 98964099989511) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 963872582892437562) (lf 12282388643) (lf 12282388643)) (node (lf 14564237461) (lf 972862191437545486) (lf 14564237461) (lf 14564237461)) (node (lf 2056403) (lf 990895282450038844) (lf 2056403) (lf 2056403))) (node (node (lf 119859250946194) (lf 9060679792) (lf 119859250946194) (lf 119859250946194)) (node (lf 833265998702641304) (lf 1026940569861783642) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610245001371) (lf 8560289127390813863950) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 792723698531827748) (lf 3195139) (lf 3195139))) (node (node (lf 8412526040113757855876) (lf 783720900679024684) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15369543875) (lf 5460875833932270125068) (lf 15369543875) (lf 15369543875)) (node (lf 123709890961617) (lf 972858889278570516) (lf 123709890961617) (lf 123709890961617)) (node (lf 3506487) (lf 8560181059691454447664) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 7674737348549831868472) (lf 1597573)) (node (lf 3288670245) (lf 981879284820557868) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 7231790286609372577804) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076771388835266596) (lf 882790199426842646) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476885643) (lf 3416479) (lf 8560280156475442823248) (lf 11476885643)) (node (lf 25841409253391) (lf 1026919678603984948) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 8560181039900245147660) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315693613) (lf 8191246163922941165590) (lf 7315693613) (lf 7315693613))) (node (node (lf 29139004497941) (lf 112159246368844) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 981896876469731404) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038389123694614) (lf 747675607630135310) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800663) (lf 999920073890840668) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375612431) (lf 95665028186140) (lf 6375612431) (lf 6375612431)) (node (lf 4094124085) (lf 139646433362022) (lf 4094124085) (lf 4094124085)) (node (lf 15101305037) (lf 972862191840198676) (lf 15101305037) (lf 15101305037)) (node (lf 3178773) (lf 8117360117232259432486) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155205) (lf 3473751) (lf 936852081955291196) (lf 1155205)) (node (lf 8560118009301034123428) (lf 819750797209681966) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638077641) (lf 792718206208180236) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563297027211302) (lf 8560009908611962896406) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 918828891648401540) (lf 7516422151) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1071953480082866318) (lf 1008906378532208694) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 123159329734856) (lf 6936642382528994508814) (lf 123159329734856) (lf 123159329734856)) (node (lf 8523735087) (lf 936836693758705696) (lf 8523735087) (lf 8523735087))) (node (node (lf 963853893275631750) (lf 1008923973335646294) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407855638) (lf 117655797940302) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 8191183109130111352846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056379) (lf 7305739403486046912544) (lf 2056379) (lf 2056379))) (node (node (lf 15100813457) (lf 112155421147164) (lf 15100813457) (lf 15100813457)) (node (lf 69823216705591) (lf 114359544864848) (lf 69823216705591) (lf 69823216705591)) (node (lf 6376054863) (lf 7674584206371291693076) (lf 6376054863) (lf 6376054863)) (node (lf 3211553) (lf 999890383050096678) (lf 3211553) (lf 3211553)))) (node (node (node (lf 335879) (lf 3514795) (lf 8560289152679581302844) (lf 335879)) (node (lf 6862972516324592599178) (lf 1008901981559586862) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 8117288045344570212364) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108407095464) (lf 792716001950433302) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 3288473615) (lf 963865986829303854) (lf 3288473615) (lf 3288473615)) (node (lf 11879686313) (lf 100063612026934) (lf 11879686313) (lf 11879686313)) (node (lf 14430134419) (lf 7969669057857863204878) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 1044931880908816432) (lf 811091) (lf 811091))) (node (node (lf 12416393367) (lf 123154362990688) (lf 12416393367) (lf 12416393367)) (node (lf 31339772813337) (lf 981902374564741206) (lf 31339772813337) (lf 31339772813337)) (node (lf 1008925627905540248) (lf 8117450176030667472910) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1040505) (lf 7969930276531855818784) (lf 1040505) (lf 1040505))) (node (node (lf 88255274414891845003001860) (lf 119854821228572) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4765294659) (lf 1022431476434206768) (lf 4765294659) (lf 4765294659)) (node (lf 6510321745) (lf 7969822183543728963604) (lf 6510321745) (lf 6510321745)) (node (lf 3506479) (lf 7969840213335401267248) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1646725) (lf 3539307) (lf 7969930296323065118788) (lf 1646725)) (node (lf 103915728511117) (lf 8265060178308352278580) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960629901) (lf 7969822179145682452492) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958115) (lf 7674692293861860409366) (lf 1958115) (lf 1958115))) (node (node (lf 14027071633) (lf 837769595174993974) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 1008908579166224442) (lf 1482805) (lf 1482805)) (node (lf 16443285653) (lf 6051252710184853962766) (lf 16443285653) (lf 16443285653)) (node (lf 9224480056518695862450) (lf 114359544709182) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888187405) (lf 139647037456496) (lf 18143888187405) (lf 18143888187405)) (node (lf 11584834534455804051498) (lf 1144034160576168026) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9224362949183415074970) (lf 6124994653782087483412) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3482023) (lf 828752495550857252) (lf 3482023) (lf 3482023))) (node (node (lf 56628540203047) (lf 9371756731943835041836) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369609413) (lf 6051171644292049518604) (lf 15369609413) (lf 15369609413)) (node (lf 1013431976714764496) (lf 8117459186528457113620) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227961) (lf 8117540266714912718896) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 286727) (lf 3391803) (lf 846777889176649784) (lf 286727)) (node (lf 100617059360931) (lf 837764096744439852) (lf 100617059360931) (lf 100617059360931)) (node (lf 56630687948871) (lf 7674485122781442850828) (lf 56630687948871) (lf 56630687948871)) (node (lf 1013430876934635680) (lf 8117540251321749930004) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1646745) (lf 3424627) (lf 8117504250012521594950) (lf 1646745)) (node (lf 6936768500368374268044) (lf 98963563331636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 7969840193544191967244) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859755) (lf 882787994900611094) (lf 1859755) (lf 1859755))) (node (node (lf 10134659219) (lf 100063074762757) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 102262635364410) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269451923604) (lf 7674566188674247294990) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 958565) (lf 990899680496549956) (lf 958565) (lf 958565))) (node (node (lf 51131384602653) (lf 810742494416699420) (lf 51131384602653) (lf 51131384602653)) (node (lf 103916399648923) (lf 123152819339360) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869901) (lf 7969669061156398088212) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 7674692301558441803812) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3490125) (lf 8117504242315940200504) (lf 1204363)) (node (lf 7046897705) (lf 1144008871808647212) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 8191020978444014092300) (lf 5973352521) (lf 5973352521)) (node (lf 128108474179749) (lf 999883789738688534) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 1144013269855158324) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412361) (lf 8117540246923703418892) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676909) (lf 8560262110191096102934) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147925139) (lf 112159246712908) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 1026932872072429644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 6789194530728616263694) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783959) (lf 8117306070738196004896) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375858191) (lf 98964099989532) (lf 6375858191) (lf 6375858191)) (node (lf 4094074925) (lf 1044959917650018318) (lf 4094074925) (lf 4094074925)) (node (lf 6510338139) (lf 6789122476433113088020) (lf 6510338139) (lf 6510338139)) (node (lf 3162391) (lf 7305739406784581795878) (lf 3162391) (lf 3162391)))) (node (node (node (lf 122887) (lf 3277145) (lf 7969885255928744820796) (lf 122887)) (node (lf 3959775267) (lf 9371783754641110941742) (lf 3959775267) (lf 3959775267)) (node (lf 6107537483) (lf 972862191303327756) (lf 6107537483) (lf 6107537483)) (node (lf 62129454243913) (lf 6494001593950499291158) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 43433863536651) (lf 819749693805658119) (lf 43433863536651) (lf 43433863536651)) (node (lf 62125695688749) (lf 963870382661222454) (lf 62125695688749) (lf 62125695688749)) (node (lf 1008921229187940496) (lf 8191020979543525720078) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7584161873) (lf 846766900234387492) (lf 7584161873) (lf 7584161873))) (node (node (lf 1677910037) (lf 1144031962157006934) (lf 1677910037) (lf 1677910037)) (node (lf 101717107957911) (lf 123152148201550) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691792317210438467608) (lf 8117414147233648443406) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 761917) (lf 7305757417884556427296) (lf 761917) (lf 761917))) (node (node (lf 11476967587) (lf 117653516173340) (lf 11476967587) (lf 11476967587)) (node (lf 8523341879) (lf 138003608715358) (lf 8523341879) (lf 8523341879)) (node (lf 140202833862871) (lf 8117315071340380995604) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260709) (lf 6936804530807277813808) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335897) (lf 3359079) (lf 1044943972181000254) (lf 335897)) (node (lf 33538124849165) (lf 95665565597742) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 8117315066942334484492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909387) (lf 6936804516513626652694) (lf 909387) (lf 909387))) (node (node (lf 3288604689) (lf 95666572230702) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 8265060181606887161914) (lf 3959857203) (lf 3959857203)) (node (lf 14564352149) (lf 747682210068611086) (lf 14564352149) (lf 14564352149)) (node (lf 2007267) (lf 999900282681540664) (lf 2007267) (lf 2007267))) (node (node (lf 12416458905) (lf 125353252028516) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289750265880) (lf 117655261200470) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1558296054712647754) (lf 8560181040999756775438) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 8523751521) (lf 8560262115688654241824) (lf 8523751521) (lf 8523751521))) (node (node (lf 99517413531813) (lf 125352379449372) (lf 99517413531813) (lf 99517413531813)) (node (lf 8338874188302428700867) (lf 1044959920737026108) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510223393) (lf 7674692292762348781588) (lf 6510223393) (lf 6510223393)) (node (lf 3260721) (lf 936845484885524528) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548875) (lf 3522875) (lf 8191201146618365050936) (lf 548875)) (node (lf 819750800968704134) (lf 94566053691436) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 109964519030918) (lf 693635715870916620) (lf 109964519030918) (lf 109964519030918)) (node (lf 1876195) (lf 8560280123490093989908) (lf 1876195) (lf 1876195))) (node (node (lf 9597722763) (lf 3252619) (lf 8560262136579375169606) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 981883682330198068) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784527) (lf 936825693676224524) (lf 52232238784527) (lf 52232238784527)) (node (lf 9224444023323630321834) (lf 990874387568115734) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403111059) (lf 100063611633669) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025196665124454420) (lf 981896874993238092) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775721031) (lf 8560009904213916385294) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443547829) (lf 999907979262935110) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569869) (lf 981879282806915100) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126003273486450842) (lf 1144037459111116896) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332555702301) (lf 720660612706992148) (lf 53332555702301) (lf 53332555702301)) (node (lf 3326217) (lf 1044925280483262500) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3457359) (lf 8191327247407931654200) (lf 1597587)) (node (lf 15637749927) (lf 6862999539014284247086) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 675616914080448524) (lf 14027399367) (lf 14027399367)) (node (lf 8707908163813707907236) (lf 6936696430122569564182) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 81000834017453136398098436) (lf 3473791) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318524477583) (lf 8264979114614571089974) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434513) (lf 8560289126291302236172) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211047) (lf 747685509408800800) (lf 7584211047) (lf 7584211047))) (node (node (lf 5838675991) (lf 9060532302) (lf 5838675991) (lf 5838675991)) (node (lf 9002857885867424645268) (lf 112158239932492) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976533143) (lf 8117360104038119899150) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121032793) (lf 6936768493214165762080) (lf 8121032793) (lf 8121032793))) (node (node (lf 1288081174635397134) (lf 100063611633692) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 12685107381) (lf 1130524462816133142) (lf 12685107381) (lf 12685107381)) (node (lf 52232909938767) (lf 7674566191972782178324) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326231) (lf 846767993571999782) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1171591) (lf 3391835) (lf 8191291220809935880252) (lf 1171591)) (node (lf 12550774955) (lf 95665565319214) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 6493974566855176880140) (lf 13758980291) (lf 13758980291)) (node (lf 62129454227529) (lf 7674593214670058078230) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 79174434898054) (lf 1026915279751708679) (lf 79174434898054) (lf 79174434898054)) (node (lf 11216124826914795126824) (lf 981884782378696758) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5839151123) (lf 6124994650483552600078) (lf 5839151123) (lf 5839151123)) (node (lf 974965) (lf 990883187822133286) (lf 974965) (lf 974965))) (node (node (lf 3825410069) (lf 119855828107354) (lf 3825410069) (lf 3825410069)) (node (lf 828762948696850582) (lf 125352379449422) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12691900407449987383320) (lf 891790796243058702) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14093884494345342271550) (lf 882793492458749984) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8338730055520019054755) (lf 139646433083420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12685025441) (lf 1022418281489170468) (lf 12685025441) (lf 12685025441)) (node (lf 139653010940122) (lf 7969786154746709934100) (lf 139653010940122) (lf 139653010940122)) (node (lf 3375405) (lf 7969822198936891752496) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1187975) (lf 3506535) (lf 990910671452045374) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 819754096281436212) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301381) (lf 7969786150348663422988) (lf 121510062301381) (lf 121510062301381)) (node (lf 614443) (lf 7969822184643240591382) (lf 614443) (lf 614443))) (node (node (lf 10805715087) (lf 98964972896308) (lf 10805715087) (lf 10805715087)) (node (lf 12148170915) (lf 102262098214970) (lf 12148170915) (lf 12148170915)) (node (lf 16443482329) (lf 882790198889971726) (lf 16443482329) (lf 16443482329)) (node (lf 2023651) (lf 891816090647707708) (lf 2023651) (lf 2023651))) (node (node (lf 120409073868939) (lf 8053981189) (lf 120409073868939) (lf 120409073868939)) (node (lf 12416639129) (lf 1144031961552978006) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439131) (lf 8117540248023215046670) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121098337) (lf 8560036937906308562980) (lf 8121098337) (lf 8121098337))) (node (node (lf 8412490009117514285188) (lf 139646433361948) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940559313576148996) (lf 1044959922079203408) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123710025179345) (lf 8560136008302017871892) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408183) (lf 8560172052492199690288) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 990893079265787960) (lf 1138821)) (node (lf 3288670247) (lf 963864885774172204) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 6789068428839538032652) (lf 1646665) (lf 1646665)) (node (lf 57731139018789) (lf 792718206879268886) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403045515) (lf 3219847) (lf 8191327260602071187536) (lf 10403045515)) (node (lf 26941189316623) (lf 1008905280631341108) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 8191237151226128269324) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194637) (lf 8191237156723686408214) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161240211) (lf 963872583899070522) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 963882477960216652) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 7674584203072756809742) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 990910675612827736) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228128791) (lf 94566053412892) (lf 4228128791) (lf 4228128791)) (node (lf 1548349) (lf 1144039658134306916) (lf 1548349) (lf 1548349)) (node (lf 15101305051) (lf 846761402273595412) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 6789194543922755797030) (lf 3293453) (lf 3293453)))) (node (node (node (lf 172037) (lf 3342673) (lf 8560289150480558047288) (lf 172037)) (node (lf 12416589993) (lf 9371756733043346669614) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 8191029985643268849676) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798918) (lf 7969714098252183502870) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 918813498284261508) (lf 3309953) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 792729753094504590) (lf 918834387595395126) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 101553901350691461164236816) (lf 6124985643284297842702) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449927759) (lf 87971265495072) (lf 7449927759) (lf 7449927759))) (node (node (lf 118209782161559) (lf 9060679758) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772698647) (lf 981902372551442510) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 828740400922951694) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643491687329514818043960) (lf 8117360113933724549152) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6509830173) (lf 102262098051100) (lf 6509830173) (lf 6509830173)) (node (lf 103916332548268) (lf 137999447965728) (lf 103916332548268) (lf 103916332548268)) (node (lf 6376087631) (lf 8560009907512451268628) (lf 6376087631) (lf 6376087631)) (node (lf 3473695) (lf 936839987327385638) (lf 3473695) (lf 3473695)))) (node (node (node (lf 57349) (lf 3539291) (lf 8560262131081817030716) (lf 57349)) (node (lf 11745452171) (lf 963865985822670894) (lf 11745452171) (lf 11745452171)) (node (lf 14698504331) (lf 7305631306099873546252) (lf 14698504331) (lf 14698504331)) (node (lf 128108407095464) (lf 8560036930209727168534) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1187857) (lf 1144008871808172039) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 1026920778115612726) (lf 11879702701) (lf 11879702701)) (node (lf 1728659) (lf 675618013592076302) (lf 1728659) (lf 1728659)) (node (lf 974947) (lf 936845489851727920) (lf 974947) (lf 974947))) (node (node (lf 5973155865) (lf 123153356161029) (lf 5973155865) (lf 5973155865)) (node (lf 1107986675685179542) (lf 139646433361998) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123709622509721) (lf 1044913185855356942) (lf 123709622509721) (lf 123709622509721)) (node (lf 140204511772894) (lf 999887084515213344) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 55528894341157) (lf 1144031961552699420) (lf 55528894341157) (lf 55528894341157)) (node (lf 12617908384) (lf 1044959919260631078) (lf 12617908384) (lf 12617908384)) (node (lf 6510338137) (lf 6936804515414115024916) (lf 6510338137) (lf 6510338137)) (node (lf 3408175) (lf 7231970450385677025328) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1187973) (lf 3441003) (lf 1044956066809086014) (lf 1187973)) (node (lf 95119232770189) (lf 837768494790950964) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 6936804511016068513804) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056429) (lf 846759197478977558) (lf 2056429) (lf 2056429))) (node (node (lf 11879456909) (lf 98965107179572) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 981886980865081402) (lf 12282388627) (lf 12282388627)) (node (lf 16443449493) (lf 990876589947060238) (lf 16443449493) (lf 16443449493)) (node (lf 1859795) (lf 999902481704796220) (lf 1859795) (lf 1859795))) (node (node (lf 119859250946186) (lf 139646433361925) (lf 119859250946186) (lf 119859250946186)) (node (lf 1531963) (lf 119854284456026) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 693636815919431700) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3219847) (lf 7674638258362913259556) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 6862999537914772619308) (lf 1368103) (lf 1368103)) (node (lf 13758963909) (lf 5534662810227242549260) (lf 13758963909) (lf 13758963909)) (node (lf 123709890961569) (lf 990873288056487956) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522871) (lf 8117504237917893689392) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 7969885253729721565240) (lf 1138823)) (node (lf 3825541157) (lf 1008900882047959084) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 7305577262904345001996) (lf 7047028807) (lf 7047028807)) (node (lf 130307766132933) (lf 891797398681600022) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13624369291) (lf 3441021) (lf 8560289163674697580624) (lf 13624369291)) (node (lf 34637770711055) (lf 1026919679140855860) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 7969930265536739541004) (lf 1712209) (lf 1712209)) (node (lf 893005) (lf 8117504223624242528278) (lf 893005) (lf 893005))) (node (node (lf 83417800140907063963435012) (lf 963882479503720524) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702591025317) (lf 981896877006602316) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110882003) (lf 7305658328797149446158) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800631) (lf 1044956070164627548) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375858209) (lf 95665565057052) (lf 6375858209) (lf 6375858209)) (node (lf 33539064438813) (lf 139646433427558) (lf 33539064438813) (lf 33539064438813)) (node (lf 123160135155916) (lf 990876590349713428) (lf 123160135155916) (lf 123160135155916)) (node (lf 3195157) (lf 8191147093527231856678) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1220741) (lf 3490135) (lf 972880879511126076) (lf 1220741)) (node (lf 1400875) (lf 819750797746552878) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 828747003227209740) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 6936714444521079078934) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 9060614172) (lf 1171471) (lf 1171471)) (node (lf 1071953480082833550) (lf 100063074959414) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1008921229187940496) (lf 666610814337318926) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7449731119) (lf 972865490777735200) (lf 7449731119) (lf 7449731119))) (node (node (lf 7896026202252887867526) (lf 117656804704342) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104703966975552176150) (lf 1144031961552699470) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777753) (lf 8560117990604973473806) (lf 1777753) (lf 1777753)) (node (lf 958557) (lf 7969822190140798730272) (lf 958557) (lf 958557))) (node (node (lf 123156108083344) (lf 981896874993221660) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228341807) (lf 138002669191248) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 7969732111551181389844) (lf 8523604055) (lf 8523604055)) (node (lf 3244321) (lf 1044926379994890278) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598023) (lf 3375461) (lf 990899676335603774) (lf 598023)) (node (lf 1417261) (lf 1008901982096457774) (lf 1417261) (lf 1417261)) (node (lf 51132727140365) (lf 8191075021639542636556) (lf 51132727140365) (lf 51132727140365)) (node (lf 909421) (lf 7674638250666331865110) (lf 909421) (lf 909421))) (node (node (lf 5435957263) (lf 1008901983103090734) (lf 5435957263) (lf 5435957263)) (node (lf 11879686289) (lf 100063612108854) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 8117243010447808053262) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 846777895350665272) (lf 811059) (lf 811059))) (node (node (lf 14563877015) (lf 1144037459715145824) (lf 14563877015) (lf 14563877015)) (node (lf 66524279136309) (lf 9371927891819419615318) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 8191237152325639897102) (lf 1794139) (lf 1794139)) (node (lf 1040497) (lf 8117504229121800667168) (lf 1040497) (lf 1040497))) (node (node (lf 88255274414894044227608580) (lf 1144034160575987740) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13356277955) (lf 1044959919931719728) (lf 13356277955) (lf 13356277955)) (node (lf 6510321697) (lf 8117396136133673811988) (lf 6510321697) (lf 6510321697)) (node (lf 3522863) (lf 8117414165925346115632) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1253521) (lf 3285391) (lf 8191291225207982391364) (lf 1253521)) (node (lf 103915460010125) (lf 918833287546896436) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 8117396131735627300876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056431) (lf 7969840199041750106134) (lf 2056431) (lf 2056431))) (node (node (lf 14027202705) (lf 100064618463286) (lf 14027202705) (lf 14027202705)) (node (lf 29140480991253) (lf 9371954898024021098554) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269854691524) (lf 6493974567954688507918) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007157) (lf 118757591285822) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477269) (lf 139646433427461) (lf 33537319477269) (lf 33537319477269)) (node (lf 1414164371881812018) (lf 1144034160576233562) (lf 1414164371881812018) (lf 1414164371881812018)) (node (lf 9224371956382669815962) (lf 6789077440436839301140) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3514795) (lf 7674674287159932289060) (lf 3514795) (lf 3514795))) (node (node (lf 88858040197222780681601030) (lf 7896026213243641315372) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 6493893502061884063756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8302034753247350751392) (lf 8560181044298291658772) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3277113) (lf 8560262124484747264048) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 548871) (lf 3440955) (lf 7674692312553558081592) (lf 548871)) (node (lf 6715398561535624495238) (lf 918828889500385324) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98530627489893313900199942) (lf 7969633027961332547596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827491) (lf 8191327227616722354196) (lf 827491) (lf 827491))) (node (node (lf 1646761) (lf 3473779) (lf 8560226107782356140102) (lf 1646761)) (node (lf 8707709976289488486564) (lf 98964100202548) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 8117414146134136815628) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056395) (lf 891795194289569814) (lf 2056395) (lf 2056395))) (node (node (lf 10403094675) (lf 100064484524086) (lf 10403094675) (lf 10403094675)) (node (lf 64324987297813) (lf 1144016568390123578) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854576788) (lf 7969714093854136991758) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 958517) (lf 999906879751307332) (lf 958517) (lf 958517))) (node (node (lf 33537050976269) (lf 837764092583575580) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399583387) (lf 123153356210272) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398229021) (lf 8117243013746342936596) (lf 51133398229021) (lf 51133398229021)) (node (lf 3227913) (lf 8191201135623248773156) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3359055) (lf 8191291218610912624696) (lf 1335435)) (node (lf 11342766245) (lf 94566053969964) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 8559955859918876213260) (lf 7047094345) (lf 7047094345)) (node (lf 130307497435301) (lf 1044919786012475414) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91277957943849737030778894) (lf 98964100481076) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434569) (lf 8191327223218675843084) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906480301) (lf 8191345243114743496726) (lf 15906480301) (lf 15906480301))) (node (node (lf 12147957909) (lf 117656804573262) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759956) (lf 1026932872743518284) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 6936768483318561112078) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783927) (lf 8191093047033168429088) (lf 17114783927) (lf 17114783927))) (node (node (lf 1288081172622131214) (lf 1144013269854748700) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 4094074909) (lf 1044959918052671508) (lf 4094074909) (lf 4094074909)) (node (lf 53332690001999) (lf 6936696429023057936404) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211543) (lf 7674674288259443916838) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 3293529) (lf 8117459208518689669180) (lf 188423)) (node (lf 3959775243) (lf 918829989012013102) (lf 3959775243) (lf 3959775243)) (node (lf 5302214723) (lf 990876589812842508) (lf 5302214723) (lf 5302214723)) (node (lf 62129454243881) (lf 6789149499130388987926) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5301985295) (lf 837764097616855084) (lf 5301985295) (lf 5301985295)) (node (lf 62125695688745) (lf 963870383332311094) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728595) (lf 8559955861018387841038) (lf 1728595) (lf 1728595)) (node (lf 7584161841) (lf 990882088310505508) (lf 7584161841) (lf 7584161841))) (node (node (lf 3825410071) (lf 119855827959898) (lf 3825410071) (lf 3825410071)) (node (lf 101717107859607) (lf 123152819290190) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987498008) (lf 8191201123528620867598) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1711431637323710524) (lf 8117414157129253093408) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 12013838499) (lf 119852807864348) (lf 12013838499) (lf 12013838499)) (node (lf 8523341871) (lf 127558583795816) (lf 8523341871) (lf 8523341871)) (node (lf 140202699612375) (lf 6936768486617095995412) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309861) (lf 828759092620623920) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598041) (lf 3408231) (lf 990906273405468734) (lf 598041)) (node (lf 90671650296583557193433100) (lf 1144009971320356910) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939107644646129676) (lf 8560036924712169029644) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909355) (lf 828744798969462806) (lf 909355) (lf 909355))) (node (node (lf 5436088337) (lf 95666438078510) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 918836586081779770) (lf 3959873587) (lf 3959873587)) (node (lf 14832787653) (lf 792718206342397966) (lf 14832787653) (lf 14832787653)) (node (lf 2007251) (lf 1044936278955327544) (lf 2007251) (lf 2007251))) (node (node (lf 14563942553) (lf 8926396518) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289616048152) (lf 117655798071382) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1558297154224275530) (lf 8117504219226196017166) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 991345) (lf 8191345248612301635616) (lf 991345) (lf 991345))) (node (node (lf 125906229469349) (lf 7517028380) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 127558583386174) (lf 1613893) (lf 1613893)) (node (lf 123710025212121) (lf 7969840197942238478356) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309873) (lf 990888681219276848) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286739) (lf 3309885) (lf 8560136028093227171896) (lf 286739)) (node (lf 819750800901554310) (lf 8043744281021662281772) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 963880284776317062) (lf 5903624713299868942348) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859779) (lf 8560289130689348747284) (lf 1859779) (lf 1859779))) (node (node (lf 10403029131) (lf 3424633) (lf 8191345269503022563398) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 981883682867068980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 43435743043599) (lf 990868890009976844) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 999881586957074454) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 100064484589622) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 112157702864972) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52232775720983) (lf 6936714440123032567822) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007221) (lf 990906277566316624) (lf 2007221) (lf 2007221))) (node (node (lf 10478164998020239958036) (lf 1008900880973791260) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1126003273486385306) (lf 125351842594916) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6510321693) (lf 747682210471264276) (lf 6510321693) (lf 6510321693)) (node (lf 3195149) (lf 8560181053094384680996) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3490127) (lf 8560262128882793775160) (lf 1597603)) (node (lf 11879653541) (lf 8264952088618760306734) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 7305586270103599759372) (lf 14564270279) (lf 14564270279)) (node (lf 9003056068993060733092) (lf 720658407912374294) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 112711552835723) (lf 3506559) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403519221903) (lf 837769594302578742) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192781) (lf 5534689832924518449166) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211023) (lf 792721505682587680) (lf 7584211023) (lf 7584211023))) (node (node (lf 5838659603) (lf 8926396494) (lf 5838659603) (lf 5838659603)) (node (lf 1499191) (lf 112158240014412) (lf 1499191) (lf 1499191)) (node (lf 135804653068439) (lf 8191147080333092323342) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121032761) (lf 792721499508572192) (lf 8121032761) (lf 8121032761))) (node (node (lf 1318945) (lf 1144014369366392860) (lf 1318945) (lf 1318945)) (node (lf 12685107373) (lf 1022439171270885398) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 7969714097152671875092) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490077) (lf 8117414160427787976742) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1237127) (lf 3440987) (lf 8560226102284798001212) (lf 1237127)) (node (lf 11611234443) (lf 1144009971320078382) (lf 11611234443) (lf 11611234443)) (node (lf 14698520779) (lf 6789122472035066576908) (lf 14698520779) (lf 14698520779)) (node (lf 62129454227497) (lf 7969741119849947774998) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 783705509597364358) (lf 94564845453319) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11216124826914795126800) (lf 1008906379606097974) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761491) (lf 6493929531958414721038) (lf 1761491) (lf 1761491)) (node (lf 958563) (lf 1044926383350677542) (lf 958563) (lf 958563))) (node (node (lf 5972893717) (lf 123154362843232) (lf 5972893717) (lf 5972893717)) (node (lf 1107986675685277862) (lf 7517028430) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101272279) (lf 936826793187852302) (lf 15101272279) (lf 15101272279)) (node (lf 140204310388959) (lf 891800691847708704) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1351717) (lf 981902372551442460) (lf 1351717) (lf 1351717)) (node (lf 12416589985) (lf 1022420480512458788) (lf 12416589985) (lf 12416589985)) (node (lf 139652943790294) (lf 8117360107336654782484) (lf 139652943790294) (lf 139652943790294)) (node (lf 3440941) (lf 8117396151526836600880) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253511) (lf 3539303) (lf 999917870841004094) (lf 1253511)) (node (lf 90673421238059478307602444) (lf 837768491972378676) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323589) (lf 8117360102938608271372) (lf 130306155323589) (lf 130306155323589)) (node (lf 13355938164704931299370) (lf 8117396137233185439766) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 11879456911) (lf 98964099989509) (lf 11879456911) (lf 11879456911)) (node (lf 12148170899) (lf 102262635085882) (lf 12148170899) (lf 12148170899)) (node (lf 14832836757) (lf 891797398144729102) (lf 14832836757) (lf 14832836757)) (node (lf 2023635) (lf 936852086921494588) (lf 2023635) (lf 2023635))) (node (node (lf 102264984453258) (lf 8926462064) (lf 102264984453258) (lf 102264984453258)) (node (lf 12416622761) (lf 1008926170815397978) (lf 12416622761) (lf 12416622761)) (node (lf 121510733373595) (lf 8191327224318187470862) (lf 121510733373595) (lf 121510733373595)) (node (lf 1729451534196801632) (lf 6789194542823244169252) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 8412526037914533249156) (lf 139646433427484) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940561512800755716) (lf 1044959922616074328) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 123710025179297) (lf 891794094777942036) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424567) (lf 7674737344151785357360) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 999900278654746680) (lf 1204357)) (node (lf 3825541159) (lf 963864886311043116) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 6936642381429482881036) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280644) (lf 846761402407813142) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476787339) (lf 3375485) (lf 8560262142076933308496) (lf 11476787339)) (node (lf 34637904994319) (lf 9371954894725486215220) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465358) (lf 7969885229540465754124) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194605) (lf 7674737329858134196246) (lf 7584194605) (lf 7584194605))) (node (node (lf 7748434236364146507923) (lf 102263507779642) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 963882478497087564) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 8560027918612425900046) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 999917874867585112) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375612439) (lf 1144008871808172060) (lf 6375612439) (lf 6375612439)) (node (lf 33539064504365) (lf 1144039658134372452) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890977997) (lf 84672327958548) (lf 123709890977997) (lf 123709890977997)) (node (lf 3162383) (lf 6936768496512700645414) (lf 3162383) (lf 3162383)))) (node (node (node (lf 303109) (lf 3408215) (lf 882808885621538876) (lf 303109)) (node (lf 15637815465) (lf 6863008546213539004462) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 720660612170121228) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798886) (lf 8117288050842128351254) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7527046280383705464964) (lf 94566925828124) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071953480082866342) (lf 9371864823832450269238) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 123709085556937) (lf 6493920524759159963662) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449927727) (lf 882793498230161440) (lf 7449927727) (lf 7449927727))) (node (node (lf 118209782145171) (lf 139647037456462) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 117654589980750) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 7305739393590442262542) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089211) (lf 8191147090228696973344) (lf 2089211) (lf 2089211))) (node (node (lf 10625756950164750401552) (lf 102262634922012) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 34638576148527) (lf 138001058578488) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523604059) (lf 738671706910261268) (lf 8523604059) (lf 8523604059)) (node (lf 3490079) (lf 972868784883220518) (lf 3490079) (lf 3490079)))) (node (node (node (lf 139271) (lf 3277149) (lf 8191345264005464424508) (lf 139271)) (node (lf 12550758563) (lf 981880383795314734) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 7674566187574735667212) (lf 1679437) (lf 1679437)) (node (lf 128108407095464) (lf 6789194535126662774806) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1140973581) (lf 837765197128482862) (lf 1140973581) (lf 1140973581)) (node (lf 11879702697) (lf 1026920778652483638) (lf 11879702697) (lf 11879702697)) (node (lf 14698602707) (lf 7305586271203111387150) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 990888685380272176) (lf 974931) (lf 974931))) (node (node (lf 10268893333) (lf 123154228772960) (lf 10268893333) (lf 10268893333)) (node (lf 1107986125593821334) (lf 139646433427534) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272265) (lf 7305793436785970806798) (lf 15101272265) (lf 15101272265)) (node (lf 140204511707358) (lf 1044923081460006944) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 88253503491431971867082756) (lf 1008926169741606940) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12349472928) (lf 1022420481317765168) (lf 12349472928) (lf 12349472928)) (node (lf 53332555800657) (lf 828743699457835028) (lf 53332555800657) (lf 53332555800657)) (node (lf 3440943) (lf 7305757426680649449520) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1253509) (lf 3457387) (lf 7674737355146901635140) (lf 1253509)) (node (lf 103915460059277) (lf 9371783757939645825076) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323533) (lf 828739301411323916) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941707) (lf 7231970436092025864214) (lf 1941707) (lf 1941707))) (node (node (lf 14026940557) (lf 1144013270325116980) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 981886981401952314) (lf 12550824099) (lf 12550824099)) (node (lf 16443482309) (lf 999883789201817614) (lf 16443482309) (lf 16443482309)) (node (lf 1859763) (lf 1044938477978583100) (lf 1859763) (lf 1859763))) (node (node (lf 981886983751221386) (lf 139646903238768) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 33539064487979) (lf 119854821326938) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675162) (lf 5903633724897170210836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3416479) (lf 8117360116132747804708) (lf 3416479) (lf 3416479))) (node (node (lf 30239724216359) (lf 810742498443296812) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840344261) (lf 693632417335984140) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890896033) (lf 999880487445446676) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178809) (lf 8191291214212866113584) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 8117459206319666413624) (lf 1204359)) (node (lf 7046766629) (lf 1008900882584829996) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 7674512144379207122956) (lf 5436416069) (lf 5436416069)) (node (lf 130307766132901) (lf 936833394955386902) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 8560280160873489334360) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 9371972909123995729972) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412365) (lf 8117504218126684389388) (lf 53331750412365) (lf 53331750412365)) (node (lf 892973) (lf 8191291199919214952470) (lf 892973) (lf 892973))) (node (node (lf 10182728842672787832836) (lf 112159112429644) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103915996881045) (lf 9371927886321861476428) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881991) (lf 8117315068041846112270) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 1044957169676255326) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228046863) (lf 837768490630152220) (lf 4228046863) (lf 4228046863)) (node (lf 4094124077) (lf 139646433427568) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 999883789604470804) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 8560081975002093977638) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1351813) (lf 3178841) (lf 990895278289043516) (lf 1351813)) (node (lf 3154485291) (lf 9371765740242601426990) (lf 3154485291) (lf 3154485291)) (node (lf 8560262142083443769540) (lf 846761401736724492) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454243941) (lf 738672806421889046) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3154255887) (lf 9060679708) (lf 3154255887) (lf 3154255887)) (node (lf 1071952929991475342) (lf 100063611830326) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912656949392) (lf 7674512145478718750734) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114718383) (lf 990879889287249952) (lf 17114718383) (lf 17114718383))) (node (node (lf 963870386017198214) (lf 117656670568534) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 93696104730989123407757334) (lf 119854284357710) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769431) (lf 846754799432466446) (lf 66526963769431) (lf 66526963769431)) (node (lf 958525) (lf 8117396142730743578656) (lf 958525) (lf 958525))) (node (node (lf 2617548835) (lf 1008918473160097820) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 138003206062168) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523604047) (lf 8117306064141126238228) (lf 8523604047) (lf 8523604047)) (node (lf 3277089) (lf 8560226090190170095654) (lf 3277089) (lf 3277089)))) (node (node (node (lf 204817) (lf 3391845) (lf 936857579513495614) (lf 204817)) (node (lf 33538393350181) (lf 1026916380069101614) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458639373) (lf 8560009903114404757516) (lf 51132458639373) (lf 51132458639373)) (node (lf 893027) (lf 8117360108436166410262) (lf 893027) (lf 893027))) (node (node (lf 2214731789) (lf 95666572148782) (lf 2214731789) (lf 2214731789)) (node (lf 797232803100295312) (lf 1144014369366868022) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698569875) (lf 8191029986742780477454) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 101165405028408) (lf 679987) (lf 679987))) (node (node (lf 10805780629) (lf 125353251881060) (lf 10805780629) (lf 10805780629)) (node (lf 11511025036863824265240) (lf 1008923971121053782) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12765570287955625001034) (lf 7969885230639977381902) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1040481) (lf 8191291205416773091360) (lf 1040481) (lf 1040481))) (node (node (lf 99517413499043) (lf 123152819290140) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624713411) (lf 1022435875017654328) (lf 13624713411) (lf 13624713411)) (node (lf 6510288977) (lf 8191183112428646236180) (lf 6510288977) (lf 6510288977)) (node (lf 3178801) (lf 8191201142220318539824) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1384593) (lf 3482023) (lf 8560226106682844512324) (lf 1384593)) (node (lf 130304812884133) (lf 918833288083767348) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 8191183108030599725068) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958091) (lf 8117414151631694954518) (lf 1958091) (lf 1958091))) (node (node (lf 7674638256168252850316) (lf 963870384875814966) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538930286629) (lf 9371972912422530613306) (lf 33538930286629) (lf 33538930286629)) (node (lf 990910679371776148) (lf 6936696425724523053070) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 991349) (lf 120956614574142) (lf 991349) (lf 991349))) (node (node (lf 51129505521685) (lf 139646903238776) (lf 51129505521685) (lf 51129505521685)) (node (lf 1414164371881812010) (lf 1026943867188707424) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 1810525) (lf 6936651393026784149524) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 8117396144929766834212) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120682653817520134) (lf 819749697698054188) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 6936615359831718608908) (lf 1630279) (lf 1630279)) (node (lf 1013431976714764448) (lf 7969930269934786052116) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309881) (lf 8191345257408394657840) (lf 3309881) (lf 3309881)))))))
set_option maxRecDepth 524288 in
private def p31245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18248ad518381de03328c0c131068145fe2028634a2fb1ba417b84fd07e200c2868c58d0d420294868517b82fe365a3eac73b0fa945e6178914ea2ef10dc04450ad889e13442cc857a91e71cec8558391215a0bdc17c88f2a2eb449c03550ab8e761a2c12b825921551fee44687faa2e708cc32c487390e6226c414516f908e1ffe42c87fea293132428b40cf954e1cec0678a6d0eba452455540cf819e1cec1e18a3322de1afc8a140cf8a721cec553875d15561d5c3aa80cf0d7e1c9c7dd8a33154607ec53651718de20e2a8b7c757228545b643b866e913310146b148238e761be417b82f9104615f21c9c73b0aee1be41c947778eee22621c7c73b04a60e3a8b5c2530d1945a61fd847ca2cf1ba437c8500a2cb229c42551638e7609640b68390a2bf020404281bca2ab1dac5535145818e354a894c06b22520d9a8a0c10d028144f639d82f1071544ee39d82f1071944ce26984d5006144c639d83928fa744cc3e9510b8e761d5a29cc539151616ec5434539a26e2aac2cf873b0e4a1d52299c5390dde14ca7e3c1fb1f7118ee304863a8ea31c943a84f73845a089c31548718c2208223c0c78110e219ba6e4c7470cde225c45388709a4b16244d24cb78e760e3a3bec77d10a523d644d884c91e7115441148ef813a05ac411c45300611136228844d0061201601681708fbb18fc31b47d585e20e4a3e0c60f0c2200c23bdc89f0ef321fc41147758d2e128422180a508c918e60e582f1041d0d8612982ba83b718343529106819f033c89c41c1875e442a067d141044e08b411582290422021c041807f0d561a0433881f511ea1afc5438aa714662a8c34981c114da083c013802f0396033c20683c306c229d4553869315461afc5198a870d561a0433e81da86c31c8412182e705460dec1ca839f22890a8e304880510121ddc3bd87d510ce21dc1538f730c75076e1c583af226227e46948fe3047e123c8af41c183820cbc553869315461afc5198a870d561a0433e88f511e223cc477913d01a2031c1de8a7505e2453c89d8393072a0ebc1518d251a62440c4fc89a50fa619143ee8cb683830cbc5518609154e1a4c35f8a33150e1aac477913d1b9229d40ed82c522aa0e543bc82a70d8e40647c683610ff21dd43e081d703820dec40288090eee1dec43388770c723dce247866e8ef318243ea87d70eee1de4402886906f61b64363863683b73fac7e38f73054218fc1b087d50ff21ddc3ba88050f8207740ed839f03820dea6e4d13d065e1aac340867d11e223cc47782f1229e44ec1c98395075e3fac7e382a113f2269488186450fa637243eec781029a1f3489580a304d51dfe3bf87dca2c31f5c8abc89110d1454e12182a0a28f08fc16282a0a283451c8a08a32a28f451c547867d11ea0a4489b8aab041a455c8a9515f8c12457c859d0b30cdd454e5518609150e11248a98aa6a2bf1f548aec0c70545456e202863aa2a744f435589a50d2616248a9515990d621fc41d51578e4e167c3aa51558d0219c416082c52289454e2b191518cde214443f8876a29f1a0433e838aa29b090c1738382a297057409c51498e4e1d528a3caa70cfa23d43ae8aab0d7e0834393876b152a170c3aa5145850e27e28a1c75d1555450635f9138a0071b2c3629002a27f034c068809501de3b4a89dc6810cfa0bc489d513d8d0219f4121823f14ea27e417883af071544ee898838aa2732aac89bc75d154d44d64259133914e225a3ecc87f0fb144c616283af13f144be3ec887f115944b607680ef07ad44ae1b2806b22531ff4893c87d0f1144961ee840c865b00fc11381c303dd0c8e19186e9065902ce01d827b0165448e26b8576a243042c08486faa23f0bac1c5511d82721ca409d511b85d20d4288cc03d05d20bd40945117885a12fa88ac51d0a421bea87cc43121f1444e0e181eca2231c3c193510f80a60f84205510d80a209241258208a21708a41138286a213429c208842b085a11f2883c73b049a1a3287cc05121f14416028822b0111440e08381289e4f3c9c2b58f24a20308841af50ff8ae61a3287ec10702c204a287dc2490d4e113c34650f9841600bc20750f780a610c40444f618d8e1b2c7b050f5820e0c6c09450f3a1e202d43538286a1e300ec05950ef912a1f02875c22721d543b61e783cb1fa543ae02881c3041543a6028822904192076449881ca1cf12dc04450e5870606b4871c80511361eca870c8030ac60df442586d30f02225c3a348039006202c3c0877d112e214c2b085630da219863308746a1bf1afc3a950dd877a031c0d550db8e3a0f143a650d98876022286bd0d50e8e225c3c0880311020dec33586e0a1ab197c33186e106f643164428891100d42fe1e090c5217e1d32412c8250cde1df443c50d3914e200a260c73909a215d225dc4bb01021302868c49f08861192854d0a90af940de81b8c8308b640ea867c73b049a0ebc1c750b78c0e1c2434d90b6a19b0bac19550cb8c1a18a2864c7290df5431e39c844f0af543161e0839d04820dfa861c1e9218318341fd8630a17f22a485ec89b100942ee172837aa173181c85bc1d50c3542d621b8658a167226c43950b18e6e1d5a452c8a7114942be3be88aea15b15ec37c8390a15715ec854c4dd09be00c2853c3e10825429639387588ca7169c22184050929194632880870ca5) (ReplayFast.packedGroup 6 0x1ce485642c980a221c205fc0bf0d1e28ec56c86b70c122b1c1648add0c822b5431486a30d4a2acc4ff823f157a031c2dd8443093621cc33742c987e62b64563871f14761adc3048add0ed22b3c314863510d22244415864500fe0b2432c84111fe5191656c8ac70c5228ec35b8411157a03442dd80c7093611246b185c315950b2603f82c88c53101455e44c78ffe0d921f9cadf0eb62b7205fc0bf15ba19fc33e8a3b15b21adc3048ac70ed21d6c5678adf157a16ec20283f30e5e1cc48ac84c709922b2c2e185950ae90fce5638ad9157a101451d80c7082234dc20780ed07ad02fe1f9890715ba02fc03f8a3b15b21adc3048ac70ed21d6c5678adf08222af420780d1018e16ec20287311ac645642e184c9159512ce3b88012881f28ec5638ad908222af406880c7080a34da1f9c4b3120e04fc05f8ad915ba190456a860d0c9218f45638909120a1cbc3b4870b07e63dcc3c343f38c1a1c2c3148f7307e63e9c723840f01d204b44868fa4896707d431e8add0f0e28ec149872f0e5a1da43ad8acf15be0f5c80987370bde1d5a163c6470c8902fe32c80bf041a04fc04484b3122222cc8ed82c70ab524465cc8add14ca39145b448b3827e083432c87870e5e3e5472b8bab0c8f07ec323478795b2190456a860d0e5e3e543198e631f9112ce06a813f041a0b24111891112e225b45cc8add14ca2da40fd81311c9a391c21384b31c5206ec2ad8b890bbe393a259c3c302a217940358787111a22cc3f188310ede0b4c259823f225d244648882c9027e083432c872f1caa39745d5ca610c8a19043198bab14be39a4731c70b081e0f743144e5d83f60a4c5b281311ccd3956723864507863e8a6b5d1ad054d0b2609f820d0cb20b245cc8add14ca2da409891d685930b24488c769058e2b3a486c4050f1310648d142c9827e083432c82c91caa3eac1998fbc8c8f04c45b246458262294a164c769059207ec1498b65080704c474842c994b60b1e0dd83d6817f08343b38e5d00fa050c76d8a3d15b624344888ac9058e0b2432286470d8a3e647e5863322563fbc05f840f1a5600a406542c9922224340a18fd11ff23e7c3b5821706ca2b443fe81b910fa3ce43c480e700d6398c212815d1ff90b1e7df82c9058e0a5436386cb205235ac89580cb080600a420790869db747648a08ed59fda3b6c3628ed49fdb1b1c3658f129cbb1d9c106813f011203548ec8a3d15b6243448891e91cc6191432386c51f96479c72e4e63a3b23f447fc8f9f1cc6085c0a3912b0832107c7f991551fd947a67df82930d8e47928f3c14722554796365906aa3b347948ec86c51f323f2c19a8e5ca3cb3efc36386cb20520cd475051e38196025c8f0c0990d19477e2e18172a3bb15ac0b94fbf8d8e3efa8edcfd10e623ff28eccf9f1fa20cd47314fbf8d963efa722c13103f639128ebc1fb1ca94756342825904ae1bec26cc4d909b600c28e9cf971f8a0cd472c50afa08e18cc7d7482f8d72125c3a690af105d474607891ce87c30f8420651cf81320332897c6bb0b7e031c86d912f054d473634d81d504d1472e0298532a3931adc38c874ca38f133c2814df5991e37d40bd8f52a38b05ec6234e0ba38200ac086820906ad36a66d4817f030630926d4ce0b02f632a2629cc531b5206247a94def997a37c42458deea0d3354c834848b20c5470e7a78d0109163d428e0c04f00a20d5a8dfc01d003e05c2489c3bf076e244a8dec6090d6e1c840fd8636a377053489551b9a2c20a823e8c87f0fa146de0fd8fa2a177090c85d482d90fe20b28daceb3236705ec61f51b184860edc1bd486386121fae431887f0fd546be43088910f9d46b63ec8808910b22442638884a18b43143704bcf83aa2f3a8d5c869112220aa8d4c2f1069d469e43f8862a34b22343c3806aa34712cc8b8d17100d546860ad80888f4b224c3d248839136220c370519f90821e7644a879ca33b10842a6519b85a20d943fd87e28fdf22443f751999122221644286e08f2f224c3cb4843908622343de519790d620228acc71f0a2a456431a478f912a1e3a8cac16701f202228c9c0fb0111464685e87eca3031534893c06b224e21128b8c787111a20c23e1c88d0f8545561ee840e82eb05a4044417382ea00940b9513784820e7c1bf450786ae0d3c086815b027513fe27f86e70a0d0f8e1f183dd09f9437e17c82f708992a7639b90de901b0b9c1c18561101a204c42a45398e4646021bbd1710ea5033e54e8a8f06ee29d489b8aab019e455454a85c51516132454384490a7219d43388753134a1c443938589154629b42af84050262450e427851b1073224441c4a9d86ee29d489b8aab019e170c8aa8a9490ef1abc250866f10e61252429c85b105d212e409880c86ef1a3c33a885313f21a943538a9d154e29fc30387052286167c3ae876b15562a548c885c30b8a2a3c5438a8b088a1abc25084c90ac6212c428884f114e21fc4488897105a21dc4428747092e19bc1bb80c70dc228cc38890dea32316142c58a8f0b862a528a1caa72312450a8c7c2d5056d463616a82baa3171fc4435c87f10d5214e1cf913715562a9c120868f0ed62a548c4859f0b8617145478a871516132422486af0ace2144429887f10b621dc405866f0dba0e028c4c6750ce21d5a8c3c3b507a946168698896904f225c4538826a2b7)) (q (ReplayFast.packedGroup 6 0x157a8bfc51522fb20e44274891958e132456e871f0a7a14544489103906e440c47a90a7156545b63f38784a2d317141f9515982c204a28aac2530715451e8a88562a14302540694fbf8d463efa81ac7850fce0b4280fc7310e5a40d272bd0a1205902fe72b90a9017e407c55e807d0b6a16ec2df8acb158e2b7c26b85550e4a1d4429a867f02b215d43018597097d407e05f80831cae196456e8abd00fa2b648a3901f158e104420290210e5e42428a3cabd228e28ea72bd0a9017e020c56e8659157a45542088e5515b22b1c20286b50e26167c2e18e5715961cb439784c90892145480e883b02ce05744168f3b1cd2064c24d51558b8a39528a8d1350e8d4536268859907f613f278ccee10e5e3c628a5c70b2195451e06880c71a761cbc6b951418b360fec267854f0e1613f2897c6a322d1449604a89fea2470254066501fa226395205fcadd203e02fc88fd10b1ca9407e85480bf15ba2b6448589070eb62b7c2e285c305b22af42088ac715960f5c20285ef0bd626ac2c4901f0e62422216cc2d905ae022288ec5990981444e35f8750a2171afc85851098d7e1a3a881c63d0c822b5487ec6a30e163efe1fd90ca905f1c9454e40bf817e20bc55e90fd159e167c2da85bb0b7e2b2c5638adf0ea21c9433f8fbea1fb16ac55e48998d3a11148a890a6905f02fc87c8ad9147612748548abd105e2b7c0638add0d6e43cc69d87311ade43f45638411113143f62a790a8a1f303c40684fbf89ae15d42be85f31f7d43d64168850a1e71c4c30485c50b862b1c565840509921264415883922ae1454396888aa1431cbc85050ad8a3e156a854cacf0ed22b72853c4c90b0a4296222855e905f0f1c8e488ad105a1c6435b80c7105e12642208449088610145658ab3158e170426b8fc98b2e15d205fc0bf07e61c947e4859f0d1e19fc55e85b50b562b2c56784d7210f16542ba4dc984860e846e45029845e07ca811c2370ca93fbe224855e9f933f2456e4fed85ba0b6c0444fc9817e0fcc51d8ad90ed22b3c2e28abd018e3f243288ad50c8235cc06980951e3d3f2605f83f30e4a1da456785c50d1e19ec39b84cf0a9e1c2c37d8535021e04e27dfc5351f4b043409c4f998f0a1f9c1694f7381da022276dc5330a62136c09c4e638b82135c2ba46298d321d1a05fc0bf158e103e2dd8abc817f02fc56e8e550ed218a43978ac714762b644858411157a103c20280c701de34da314cacf017e393c56e8ad914761adc72b86289cbb090c1c14e57958e2b642e18411157a2b2c20284c920461cc44484629817e393c3148411212118a6563862915b139563ad8ade9c9f08dc32c4e4781de0342705c23f10c102fe48580be916b0f7420548a7a166219a097c151225504b6096812f09661dca44dc2f922f90a8e35e82a28f13012c3c44877888621da44ac04d23c5224e17a8e0a912318248ac480d87722032283d1c10a0d223e39c90a8911b00ec879488b8e3e45fa1bbc73706ed222602991088ca71ad4329488782fe471243fc17d236521f63589146838309340e04875876e4532432c16121e9185e3038616823b00d408e46358c1218d20ecc03703b1075e01b81d687d700e41f543e980720fa21f6c03907d902ae01980aa814f00cc05340a9806602a2056c033015904ce0238132824300d409040c9808a03220ffc04903fd07f602481fc824700d409143ef80720fba0eec03703b9047e01a811e880f012c20344098096102231bc6090c6d217e44d885e90b7229c43a4821914e219240cc87d10311f1643e87c48f2721f43c947e590fa1f9240fc87d1041204e446881e8feb204c3fa47b990261ee23d8c8130f6120f642d883c8f6f216c3db47af90b61eba430c87f22d92166448888e8fd322443f4481b91222182408c811103521264088848906b204441a480f90b2203a3f3c8590fcd1f2e42c87ca8f8f21643e3488190b222d2009c8950025205e44a88168967224c25947c991261f22370c88b0dc121ee44486e090f3221c370487591021b82337c87b0cdd1e3643c866e8f1721d4337406b8f1a01aa3c2c78b00d51e0e3c2806a8ee71e0c03540138ee6004a3eec6ad0c121f72722c5b707820df436f837f0cda1b64333874d1152213644d884d0acd186630386188c37181c30d43e180a60f82714c04d239d2eae027914a93ff01348c149118d7e442a3a8c7370ea12436027911c8c73014431c40b381ea02ca484c60d1ee5241602991249167013c8a048738e72448a438c73b223d21a611391128f0f00f487e4771845a43e23acc03d2205081e028820684130144104420b80a2082a107c051041d104e0298412881b014c206440b80a6102a208c05308211d5e02990a68eab1cdc3aa47538e6e1d4a347c7370eb1192639b90a4841b014410641ed807e07b22bcc7390af115de39c85768afb1ce42be45758e7215d22bdc7390af502e601d80b8816b00ec05a41cd8c2207321f2c60f07c904a601e812881a70134069413b809e04ea09ec04f027905060278140827f013c09f40d1809a0342065c04d0195033602680cc816f00ec05b40bb807602ea09cc04f027118ae306862a8c5f183431741eb807e07aa0f9c03f03e507be01f81ee83e300fc0f843fd80820ff21c5c73b07150e3639d838c87231cec1c8462d8c1a18b2318c60d0c61191e02691d08c8b) (ReplayFast.packedGroup 6 0x166c3a3869d1661197e05f8561109e1df445088af0e3a497491592490cbd49765aa875b16a549261d680bf0ac21df445788510fb248ac914887107aa299c11e82c124911c7638e8717173d496e38391988cbf27b455482e30e0e0e9c32f9198a4571ae486d433d858e17ac2f385c5017e48ac5ac81310e460cf457a82e7077227640b983a106fa201c3f7833b1dfa1cc45bc433d8e4604c459f857f16ea1ad420292550c76219c436886f0eee20f43fa851b0da21b7c19e83590b360f4c58d839524b31a743a3525596ea07d40fd8a570d7e2a7412986f1057e0adc8929130a45748ac05f522785ce489a928caf110ea294a924c3c3054948ae2bf82690b3648dc42788551072212c92486df0992274457883b92455492692792490dfe2da45a9925117314926927855f15da2bc49288b0084d315fc13486d10db613244e88b3916ca166c22486b5162a48dc34e88510efa2184450823d0e8e20c41d38a8884d31584428884f24922a843e887d910721b8c37883ad245220c41c683d5047a093412c82c102e2041c19581cf24aa09a44f983c324ad09a634f83a904d1495e4f982a51415495692789d1139249444f352538d3a454232fc65f0e8d482e539920b146149263a98aa10d0220c2550d24f109e1df441c88a115420b8c38391992492197c44889e69543493c5428a891542494609884050a35493e390872316c949360ab8138858f0b1c91f4a078d3e281a8c5d18b0671492e1d28746a49318243909198a48f0bac1c65245874e2aa2921c75f0ed22e7a920c3b9160d48fe91f87690eb62e2a91fcb9f247b1d7c5c4523b8cda158a705c6bd1c1548e612c8cb6a46f158c2b0844509922c5291ac449088a2c3a908c3c3242148ce1dc923185ce48be1d0921ea1871c2c861522d87720b9c915c3a106f948a61298830854b031c35e82a48abf0b9c2af485b90b6225a905c3a12415484e9098af8a44f0b8c539480d826245222afc80d0ac219ac2af52258d160a2a911c1310e46452290dc449018e1af424b42c7858e48565b7876916f10b1e2ce857f017e0b1c90a839524362be440192218772488290dd21b072a200c3b48b0524430b9c1be521f90060df290ac57f0b3a0b1c0b980bf23fe485457c83b9243b0e847745215817e4854774921b8772484a90cc15d027d485e1e183b91481485690a83a115f148561d092138ed22c12908c449018e158c0d587b910a9483e0798480a41b0e9c1d08a72a417200c43a520393a2266c4da84c904862032163c2c7075e0eb41ca92030ed2287437f869f0e8e225c8b2856308922d1a904c7250b95481e115820ca40b01fc04181bca4072a9c51387070d3e1d1c44b91652403158c2248b52858f0b1c8fcc6e30dd2453c3a942c7a3fa02fc16383c31f7f296c3b48a64858f3efc8fe80bf23fe4804163838b0c7247e45c28a5b15260e9c8fb52019dd2433c8fd51ffa3ea277a8fec6bf04a60dda8fccfbf017e47d43b491f8858f02fc340824d04ae0964129875323f6083c0b887251f5a04341638e74a3f70e9c1d489f6a3f32e6455383a723f6095c129820f23f147ee5cc837707161afc31c91f994ca47de0fd8faca3eb1da44f551f382ca06f403f83729f7f20c41758681049a095c12c838d0ea605c4377810706560c9c1b781ed07f63efc28191f1887a19628f7c50109fe47b638583fca3d7133c28051e980fa13128f3c2eb064d478e0ac8138a3b707a43528630a3b30904172838091371344322859902da226a8ebc24d0715474617586faa39f025c06951c9849a20c288fc24d10e1440e12b90a984b244ca848c09121e13f262278fc89cab22843d7819090630eb44384813902620c256cc44f0d460fec8a685ed08f92b2e26884fc957b071c0f5490d8b3213448a68fbf07f610f42ad81630a0921ee26784fc87d7205c1f543f3821a243205fcacb21520fcc05f8085157a2b642dd85bf158e2b7c26b85530ea21c9433f887a95b32b6455e83f3017e3954563840515ba447c55e8081147603440638d63085e472276dc5950bf5395656e8edb1ca92b2e5658ad90c122af435a85b515ba1c4c8488ac7080a1324535888b0e5a440c28a4edba15202fc2a98abd07e6021404091130e4a28ec0688edb018e47262188d6f0e5a35ca848cadd07e64722448c3a70e8d21ee29a8fa50af921361f4881100d50fce42683f287ef1a8c1fb90ca909b167c56c90a90b8a170c5638acb157a1c7c26484490d6a101456e8a6b0c6a1cb428a884d106d157e3be887a881f025406540bf8abe473c563840f15ba395456c80bf0abe42a455991cf158e2b7455e84110d6a1014848872d21162244565859509a2442c2bb8a3b2142031c6b151cf95ba472672a91c58e4a1d528d9c4431b91468e086916982b604e2879c769159d357e26b857c956708e432c4a6b8892132442688668abf2b7472a8ad9017e42a48b48ac7157a101435a85c315961124264841115ba167c37f889123461964879807d02c20dc46af8a6b153a1b8c37785010afe166c2af8ab313561df434e83a711421d1a8d1c07f046a08ac11c8d5f0d7e0adc15e82550199357e55e8a3b01a2031c6af872d1ac943ce55e8ad91216241c04481bb21e602f40638a3b0d7e0b648c1c2bb057a094410550f3957a1ad42e18acb0892167c879849b093a20a430288f50afe))) (q (q (ReplayFast.packedGroup 6 0x298434e849f1122209c3294e2f9c5e3a2490283cb0bbe433c0f58e671d1638fc27784eb02ce36043188e85037a0c0c54d8615010219547484a8993a22c5486783ad0d3a4344544877b112149e610f9174a4df172c0d3926ea4ef2d64178872724da495428386ab16ea07d493ac71f22b543464e88a151672434458a527384a649c654e86f1226149be2e39214a4db0bc49259254a4d70e3465b86f10d021d4a934c7930f3d499e1299130a4c745d4931526595262e040ea8a1ca4c721142a4525f821a04ea92ec8930412009c0b8525b85c60cea92cc23f0549495e576849f15cd49563938752a4971a04898523d84860dfa91dc2f10df548de38786faa40710f432d426983aa1c2430c41a7834e09a491f857f0b36480a91ac36921770ba48884b4b873642ea14fc369053d09a62ae8269034e17342e785eb16961df44508855109615fc2cd9235246239145cf8b310dfe496291ac39524220da41e95231960e1d6c5825211a41a48dc4da4b4b8aba09a439484cf0b360bc4163873b0efa228442887d90afe281c9088b4b0e8e08f43428253072a1bec1ea870f058248d429f9230a46b28a492b83c713e548c6554875b154d0b1e1d791d6834f069c197855d058d489e3938a9c969f1c4c8cc4a2185e608221ffc3bd1cb9069e51080bf0e4e15fc54e87530d56069c2f585c50b3648d42b1885110aa1df4416884b11420ffc5a79227246e48ec36986ff246148ee3a3923d0d3a0b9453e523787420e6c4d1522786d2492c1e94b4f85c20ba491892270dfe0e6c91e43ff95da2bc45208b4f1601069e39387530cf62a7439b855d0b96133c0d386fb0dfa1c2c38792130aba15fc0b983ff0ac648042248769168d0ffe42a877d1096228491b83950e8e198c34c838105ca2a6a0d3c7270ea62a7417482e10aba172c355867f0ce215fc0b981a7244e1c1c1cd83ff100648ec1c052279346489c51843ff8efa228442a884b05c20ffc1ca83810f63198c3a343ff85d248da0d3c55d0b3a133c2bf8aed136a2be45208449018e48340da856310a2215441687b10f72486c24d8191034e12741ff80a1025612042758536a4a3092415d524b86d20ecc1a8834f07ae08a416f820900fa00ac09d523d8e8e198c34e838115cd48de91e876915f2296c91b8a92a47b2c145538a65246f0ef41cd8ee8a46327ac5828a65244f0ef4917521f83aa0c22908c2f10dfa1c1c37f8705154e2e4c1b483ad0c1a0c9c27486fa944302fc17887270afe1d4c340867b071628842cd92030efa22845a54b4f818e101424d4b4b85e20e2c1ca8831075e281c3a387070dfe2a9a503c69d140d28861ca87370aba15fc2e584cf0df61bf4385870f075e28843a3889f112e469c8b292010ac611245a78a0b150a2d2c0ea86410c31288634c869f1441482e53e849f1509480e91a8562a29f0bac8ea8870a28b1ddc3a34bc388921af424d433f870a1bea134c2c704d20cfc5e150db83f614e2370c7f50dc119be0638443054e1dfc3374bc3817e2bd41dc8bc2867f02fc134857f058e276432e833f21b60f0c4888a56a1b72de438b9041075a0ebc5468a1905c60d7429f889d0fde495419c433f87520e9c50c91c9151909a605f8269067e15fc1e2875b13d648c45824fc18fce20ca19fc0bf04d215fc406859b24be1d6c597869d088a158c3be88af11420cfc86d480d8eb648f214dc75521621bc48a742698afe02fc134829b160e0ee4173921f0e3b0e844f6429b84d22e7c37f80bf058e15fc406859b13da2cc4222856310a221543be886b0f72228438e922914ce0f0c7e08b6b026206a40d7829a9f83153c5338b9b03f646f431e872d1cae3f041b7820c901b09a49218b8a8a7f1c1c34f924a84d30b1c05f853f04d220325e1c1731e012a8634e8b20901b442c2af91c5244e15fc40684c924ba480c0b9884f24162f0c92d480d95122bc4928839b100509a6163853f0afe02fc885875521621bc4392868122624284459880d228a09a40d78aa10992294c9088b3895432a842b051458ed2296c5a383c3228914fe163853e901b2da4532813107863a3a29fc57f017e2264885853f101a166c9018173246e215442592510262389409f814100fa06e40ab80251d82367c05a926182f63122406c7370ea21c9433d859b0e1e133c2a786fb0a6214d4177813900fa06e488b86028abf1c8438b8b988a7f442c44c80bf238a493c930880d0afe497442a884b24a214fc43a855f0dfe299229fcaf90a7e2c12406c80d24ba49862648b610ed22da292ec57f0ac122661d690b10d0221c2406c84f10aa20e4425880d24a10cfe35d889114ca48a4553429f875a0f4a14dc1310e4615fc2648561109e20e48a4877d114221543dc87ef075a2e7c37f859b16621a743a38731075228a49248a67078606b419d833f05361b7414f8898858f0cf4163865d8cba2dea924c2d507a9224638388908cbb1d6c5bc42c7867a02fc163857f0cba2d544e48aed0742197e4018e448cbb11242b188550efa212c457922b13da48b458342c7858e0cf42f5857f017e197c368925d0892492432e877d0ac549262bf84492492158a92fc75b13d5492605f82c7067a15fc2f5865f0da21df445088af245627b42cd8b310d3a1d1c1d491c9145119762bf88a1115e1c7486d922b0cba27244488a848e3b15fc4f68aa9074e) (ReplayFast.packedGroup 6 0x4e8c01180890ab24b2a9d5c3190f0d4ea604880930d194e9e291939ca74b15348b7d16f06cd4e8e31283fca65f089c997537d806a4df29d0c035029e10949be539f8116116c055539d82ba497a8cec0eb21e1198e267853a855f00ec079808885570aac157868c84df10540408815258a115c05a405f80be0184398836522de4672133c2670cc609ba9cdc437252d210e4218544a73317ac0de53978c460cb29cac15d0a4604ea9c9c52b022204ea5d5c10d17554e4610e833306bd4e3e11c82310c55436607e90d8a71b0ab4104802701954e2e01c842122e921fe43f8c0ca713217c4335387812a1f029c2c68527094a2e027805125154e16146937b05154e0e14982caa70318fc596537f860a49f29bed1750f3e047a9bac0eb26e94dee30686112511204e1ed8812a6f311d405a4bd1807200dc5e852698f3a49a29bbc01d00da02d29bac08d01954dce43088090701063e1be818f0f5e202a409c50d1025278e321864b13c54dc606b9174a6df055c08281288f1312243c453498c1a18449a4536d8c82190c5c0536b804a02d29b4c8190f514d9e0728f98a6cb02d49b1c02502512f7e9b1872d0e5e2f7a9b1cbe10e622fba9b0c66d0ac94d7e28f840aa6bb10cc1fe5343807a4d0a9adc6ed0dee0d429accbd3174e0c0c5f0535793ca27ac31f89e8a6ab10cc07b847109894d4e45490bd06f94d465f88bc902fe4d145e38ba700de1d62009c0130fc14d3e10582b6a2db45b4165534d97da1b2c5ee534b865a0ada9a4c23103dd4d1e1148208a68b2f1c5f8817f03062e9c5d09343820e023c3e05341810a020c32a533f90aa212c1be533d887603f4261533588624cd2893d1270a89204e21285d30912101c40984b0a67719c433c82baa673207c42253378d4a432a99ac22d0cad4cce40c8844a66308ac105532f838607aa996c0f521e14cae14e8f9698c7318c19b8c2aa6530bdc12b838aa64f057c09453258c6208cc865489b8c8a166444d53238d4e0a327b5cf831ed60cdc71e532182da48e244dc01b05d61be4374889b07e2141498fc1630eb1483e07d920e9a17342c71c819f1ea94c76076840ea637113c2cb857890471be4411488f8d16095c12c888ea63313242b3531782623a9a4cec23103e5266e4ce899aa62b140c23c8500a46f133c91b5253a14e1614929488b8c12222a989c15902754c4637c85690ae242ac898530f8d8a1252986c15b027d26763b3899c904715f422a8822a617135c29853098d4a0a2a91dc73b2475430638590c0a60f0ecc19248738b8221ca982c209069d4c0e0988e74a60317047e452ff81c20b2c05387cd8f1e1f823c0c7810f994bf64308878a5f7170c34752f9846607ca97bc7370e4e4bd617486faa5e7070c10350a98df24b648548390a1871a9c86152f18de20c92977c5c10a614bb63128502a5d707a43528286a5d30fec282514f8e76453a973d1bd03f621bc3fa8340a5cb03ec2fc81bca5c70c0c0eb52e18222043c37d52df8056009c07681590196081409c52dd82de48a406552db82060482243c6710cfe120223fc4870cee11fa23dc47b08d61a3296cc2f704ae0e4296bc11d06be1ffc3d052b1882e0f6c08f92b107d14b56352862aa5a7056c115834706e507fe19b863303fd4b4601980e30ee54b3e292840aa593037c019804702061e0c3ce92c8a59b19e43458482a59710ec26252c982f6047a963c6a3254d4b161ed83e8a587012c0238e9aa583196495fc0830ab54af607e84c4a57701f42ad52b981ee130a95bc43108214476227911ca56b1b8c3778500a56719c433f8482a56320443d152af82ce156a956c08700fe130a955c41d23494aa6393875488ef19dc345828686ab11a423b868c869b0d54378834ca54f08e490152a5829e040c288813289c7138c27886faa5470afc16f52a18226023c1c28176a53f044c37d529d838e07ba94dc31502510c86119802b22420c8494cc62303dd4a5e312865a8f8f019c031806903ae1f1c3d0879524d3047400480a6801f019c031800b001e49a21a5c34b068a1bea934c0a724d2047a94ac0f1097d4a4e2389291811e02d2310c6210cb54a3e04d81708193022c064528d811a03ac066528b8dee1bb41a95289845e07ba4dfc5850b1226fa8bbc04122ed4a1e38791330a054a1606d80d91e654a0e07380dd19f94a0601a8039006e36e293fc4d90a6922d621588b4a4fb06fc0eb527b84f207b293bd0cb07ee22d2871c3bd04864374871837ea1931cec17890c8a4df093465b4653810206f20d3c1a70b2a194a7b9cf730575434607980ba9d0b056409f4e2f81da0342544c08f02e1286604a8170867b03ac05d41a7834e0cf432e48278d761d32329c33d247d0c2e3f4830a867b069c32985c30bd6171459f857f067a0bc414f9277058e2a344338a190eee14fa329d26f0b8e15ac2bf926d017e2a2441381b51392274486781310e4649ac4c989e7075a10144d1853f113e227441688390a3216642f0865313812a264ef8b4716c2433c391926b143a2e141d6869f080a1ad45498891113e21ac31d81fb24e6296a413d26f0ad6171c2bf876924d6166454488270de244c45978b53173208f434e849f0886182435a90b31052194a413d26d017e04c425d926b0afe2a743a986710d0244c437482eb05f20bdc0a08e2f0786266c5258a471462)) (q (ReplayFast.packedGroup 6 0x5140a7814d1cb23f6c7e2852925c10036634800d252f038c7ec843b0cb1003600881011b8e1494030802d26fa1054006841b0f3511b60d08d26801b371c3d38f71002231a40068525020201849be8415023e1e743dd8fdb08da3f549e784eb1fb23f749af8f2d0bba06da236c415005a2f5c5ec8417083e3f5c7ec92cf26be4b8479692971cb10036292810100c24df420a811f0f421ffc3cf8793003e005c0168bd717b202a4006808b1da2349c08681150226396437d846d1fb64b3c7eb84191fb203c404481691f8a0c0c886d3911fa511b6080806126fa105408f8035005a11b43cdc40d1fad149602393e11cb113ee21e92ec8023371c9ed8e59002213ea137c0d501ce4a4423a8fd88023371c13793db1cb205143d3803500c22f5c5ec8ed1022a044c8868c6903123f7400893b301aa03ec7ec879b1fb617d42ad84ed279e13ac37d8fd50a4a107c9d78fd68f3703ec7ec80d5028a011c01a8061005a10942ef91270a12028e288840b1fad00466e387a704de4f6c72c910d18d206247ee8145008e3dc401a8061020201f40b381651fb63f1418181210f3e1f1405181d703ba49f400886131f2e11b499a8fd688db106c3cd40a380c2028c8ba938b084a3f547ec828f88da17dc2624285850a19e4147510d828a3dc40308101004a007c15780f321e20594446825d1f8a0c0c090879f0f8a49f48868f9684df4f7421e8fdb086e3f542188fd707b610ec7ec841501020094288826f103a4f5424593e48f4f1e9c9ee45298a524fc29f0c02b005a012c9f08fd7026e4fca9e1d3c318d14f8602493e0a6d33f7c9af81971e594d7e0b380fb27654a960b38f2d252f10c4016819726be3f7a3d3c7a7252e3f5a27dc4fb1e594a5e218802d08194a1e2188656a407009400f801700564a1a3d3cdc7028a011c01a80610202009400f8017005600b495287a71fb620447ea84370c4a4e8c89981ef05f61c3c0908501262a1e7c2368c6922ea20560718fd8902314440a28047006a0184012802b07b61e6c96d82fb03de184c1f68815102e207440887828f3714440238061004a1e6c3cf881d22ea204620380d501824f923d3d2a50f4e371c21e92971faa4da44089202a6d3007c00b80d5011205a47e283331fa5204630983db028a011c01a806100d620441f652a58836105c7ed92971fa91e9e6e38145008e00d403087a71fb610f494b8fd507b64da40358811254a184c1f65369804a007c00b80d50112059c79680d927c94a966e387a724063f6a94bc43d252d1e9e0a2810100564a943d3879d26d23f5431281ef05f604829b4d2a50f4e1e740a2936925b6184c17d81ee84df05140238061004a10ec21b8fd91faa4b441378c6880c34f6c72c8061010200947e9819f27c94fbe0838ed0a6d30f6c952936907d94bb60b382ae90870bbc888406180c23f141128fe10422196226cc02b0411018610884d9005601847f0821927c1018600f80170056009489984d9042200b45eb8bd91086371c0308fd70862082c7cb82131ee24fbc3878311259e4bb432b53efa78a07bc94c92ec908704949f7406189b24f6c72c821127ea0bec9e28fdb0a22084426c93db1cb201a40328061278a3f6c1b9816510863cb29fac11909b2084401293f51faa4fdc1b9807d02ca033479693f9a7be349a9fbc43705de1c3c94b832aa7eb040403281210f3e20649ed8e5900d208441ed93f507da3f6c3099202a7eb0f6c034806527ea4b6c309879f10320fb29fac51100d2019496d879b0f3e1e8c40e881910924fd42a253ef82c20dca999d3330a894f160b483729087178c42187ac903f081c7cb47ad836e13ee0bd93c518d113665ec8bd727de3dc41098f9706920bd4012802b002e007c016821f1fc213ec9f984d90df61c2c99a44fba7de3dc41098f970692087c7f082f50422009400f801700562f5c5ec84fb087a4fc426c86fb0e16195a27dcfd727de3dc41098f970692087c7f082f5065e4f6c72c806900ca0404012801f002e00ac5eb8bd91fb6144409987a70f521eb43ce8817103e212489985450df61c2c9fa8fd509f613dc6e38fdd0b1e047a9fac06904220f6c20383e9093e195c21d8fd8a7df0cbc9ed8e5900ca040401693ef06921ca47cb82191fc24fc47ed93f31fae144409987a70f3a205c9fa82fb063604846e353f580d2084401581ef0c2618947ea83db07d94fce218840aa7e305a421e93b9a772156a9f7c2f5042200ac5eb8bd909aa0c4437d870b03dd4fb63968548a66f07ac99b81eea7d711e405a53e981e602d29cbc70f272d4f9e07990f0a7cb033469353e388ae116c05a8c68a7c3082c7cb53df83264f7672c93db821a3b429ecd2270d7e4cc415b53d788ba02a29eac419080d4f4e11c8088a7a313442bd53cf88ba116c7ee84eb1fa94f36970813aa79710bc20553c9832a3f4a9e3c7bb036d4f160c993c3a51a349a9e0c24d22794efe04680eb01694ef623880b4a7730f541e885570a9e15649dc8e59037604ec09f836b27654eee2688576a77317bc7ef81a321d94ede21c85f90ab54ed6047888ca557012c95553b3802e007c044431d802a00740444311863a0c4437d52698f1e49a21efc3df07f94ec644188670c754ebe02583db10991e460348261001e07643e187c50f221e7c0538009023d4eb618881eea59708cc02080f708e2) (ReplayFast.packedGroup 6 0x106473d841d1d06106c73e85f31cfe17e4716817f0cb617b42e8806700c61054886910b036e1ef43fd8ab3039e046403380691cca0c8c18189a713461d841b3465b9856073c7ed8e79083239ec20d8e7d0bf238b42e8841d1d06019c0318e59050a09840db88b90f760f643c781690472029c8bb808b01e2334a0dfcfdb1cf2107474184191cf6106c73e84f309d635fc73f91d31c7a196c03f8239045a08dc7328e491cb20c0c0df908b252630aa845c1892115196e7ed8e79083639f42798d7f09d639fc8e98e3d0cb6184c1fd8fdb1cf2106473d806700c610549aa92bd185639640c487908cb710547ed8e79083a196c74151d39fb639e420e8e8323a308cc9cd50d9846e43628cfc09d01361a328c9c19b2246334a8c8cfd71d01443607e823705bd430607b93bca12b0bb4018508b84c21f1a7edc41512093f5e07d80f11c5a3f560cd8cd29f8b03f425f4f7182f6060c6bf8e7f09de39f421084f91ced3cb634e84450b0a118a6e3c15923250d06173834123220dea1f4d33307d135be39d91d098d319b4333882d10d61254362863497b30aac077889497af110c2314b5d85d24c1a42dc89105c6216a5a1c42d08192cf65a18b3d0b6a2d725a1c5bb0b622d0a422c4ff09fa1c3c3ac42bd81024aea15ac2bd0d020ad241fc24905aa4cec145481f8d7e094c15d83cd06ed20766b785111ac5206616a83d08147028c23e481585e20b1a3d3c1590f4e04ec26fc4df0ae920461cf89b28f970bc48aa479b8f3606aa3d5c0ed22451e9e0ac87a5a726497c2bd47a389ae171c2ba479b8f6e22ba3ccc36922351e0e014802d09ba05bc2bd462187320df22f0c0f30a93023c8784525992206246fb446d815e1026127809e87df35bc84a848b2115028e35390f108fd01868ba88450a9500369ee80610a120034043808301464ee47ed43ed822a4a7a051c0610a120034043802d0145040622e818901160402147c0d718d109be32881ff8d464302030c06107a1040606b80a880c34f2479690ed001a08ac7cb82311ee206fc11c8fe1010e0184016833702021eac3e581ff0f3504060808133028a4fbc6e341fd837e07f208fc3db082e0fa2008c42f011100369f793db001a3f840088fdb085214946e38061020200b472c804704de4df408f85090a223f5c205842d0f463f6208fc4290e5a047c8cf854884df3964023800d1fc200447ed84290a4a371c01a8061020200ac1f78fd70a2209bc79683ed1faa0a3c06a80f301da03ec955877318d2349c7ec8799103a1e9424580c9081204cc1488633065e207a1f6c0111fb614440068fe1085214946e383db10223dc430a83ed102e21049f6428f9b8e00942368fd908664ef46348189051e3f72236c00d1fc200447ed85251b8e009423680850bc231a49f586211fb917860068fe100223f6c0b28fc50e66011c21485251b8e00d403080e324c511b621480610bc109be7f08fdb085209ba1f7ce59004a11b4040842d08563f647ea93e30f4600447ed8dc7008e00347f084290a4a00d4030802b22ea1e0c3cf881725b60fbc17d86130c2a07bc7b845e1808e00d42f087a71e59178607385e08f4f011c01a87a3224e17440de47a381c61e9a236ce59008e00347f080111fb610a42928dc70f4614241378f2d103211b2137c03500c200940bd817f102a3b446348fdd1fb209bc2f0c5e1224d20663d185091cb218847ee8ed11cb2044c8ee91551fa6067c98e8d268c4300347f080111fb610a42928dc70202007c015818918d20abc0b28fc50e66152441f87a502660cbc10586208f4700b4205446d9fbe068c7e9401180223cb42368fd7085e00b420585270a3e39640cb8fde88db0044796846d0f463f6240ac17b02fe31a47ee87ad81ee4de23d1c02527be349c329c0f1019911b69ee8dc70a4a0044796800d1fc2039c01a806125561ef40088f2d01ce14946e385e50f590046292800d1fc2371c01a8061003e005c015816700223f6421393db1cb2011c3d18fd708da3f7c2f78653055e022463480d501da4b443c28d270f2e1ffc24580c90522067c8768fc50e5e0d94197820723a5194e0b3865288db1e8c7eb93db1cb2011c0068fe100223f6421381670a4a371c01a80610a26122423684351faa0f6c203881d0ee64b443d3c0dd278511b600f8017011203b423647a3a7b639640b3801f002e10bc04480ed1a4e1e8c0d08fde8f4710bc0b3851f0bde156a2ebc5f5037914966e3814527b9004621c935e801b371c00f800d0022052c0a78f2d09f63f6a008c00d00221e9c7b88dc7003e005c2928fdb087a13ec79685d7011203ac9fc45d7820205740b48e591f8a0c0c08e87a10ffe4432292c00d0022371c080811f0f3e206429284570bae3f5421092c507de3f5c30992868c4305640b291d28a4b371c0088525001a4dac030810101aa03dc9d08fd88baf040408f87a310921494030801f08f211c47ee8fd9274210942eb80d501ce15148bb8f2d0a12056472c8511116a3f5a294c30306cd00366e380110a4a31a400685291fb6053c40a8101023e1e7c03092970c4120560308101082a10ec40a937c8c434e2c3108fd48a5314940308101003e005c21e84f11faa4f6c72c81450a5202249dc80d526fa105c20f8fd71fb2147c9b44529828a01840b392a51e5a3f5c20b92c8801b371c5eb8bd9001a)))) (q (q (q (ReplayFast.packedGroup 6 0x3b4066540981f24ede11482de95070ef491e4a7b950629ea179c2f3276d2a0e54984a11505501e05c92c9012615ea971c7250df548ee3d1867f0ea1458e178916322761c9c91d92e2a80b00fc01e832aa8071afc3a852a782ae4a9a797cf2f1cb6064c69441e783ce078c1045401844e08229ffc08b01ae02aa9fec6e70a7545ae39b86bf22d54fee0b6816b0f814fe639293f78b8e1d5287dc7370d7e43ea3a8c5c70ea14fd66a88e8d03263d4a9f8c187186d136e30486b50892218209bc13709b6045a5a7c609169d475639491d4a7df4ea405c53ed814a323a030c42900c14e469c88380a7cb19ac36e837aa7c704ac0fa8356a7c31a8c24053df84a644c465b82f705f24c0433f845508a64be40288030a7bb04ec1a8523b82d615c43e0923aa7b7108403053d5888621828d9c69d0d7a46ca9e7c6bd10c14f260438208a78f07ec43e53c3838608229dec6ad0c861c4c31b530ba2460aea96bc72526151e3638f8609089216b420292d70f194e8e30493a2a6d701f49b5425185e609425ebc4a117ad4ee626b86faa76f0bd401853b184560ad29d7d1650ac94eb640393a58aca19a48cc532384924c8c8758286a7471c7c8cc529f85da4a7a9d0c84f10aa4664425866b07054e7e2dd8e7094d729ac445529f84964a7a9cdc029005a05ba9c8c6dd10c14e3605286a104d53d1e6f48c8702f63d1a9c5c6a110c14e160c381891e8d4dfe6848e3703423d9a9becd771b660684659537998ba2fe40d08c288763093417583b107214da62248566a6bf066c6674df582fa06046134c53888a159241ac0f501752016338867f08f912c6014880480d701ac41a84b0983337d4629817f030630629aac22b04114ce607b8548a05b448c15a501d82ba04ea736d02d1cda144c80e4b918c862e42999c09d011e120a991c28b277e0ad21c9c3930d1615e2983c869224603c495953018df20e142bd52f9856e27fc15f52f380520332978c2f7250e44c2865d3250cb2432a484c90904114b9e104834ca5cb020403f865903d618aa971d13d0d02192296dc6b5080a29ac31d488f8c5642d43184823911e208c89852d7907a146a968c631264a07aa967c86b0c754b2e1028030a593023c05c52c58fb21fc2960c6e325e14af60ad813aa577094c43852aba142034c04b8390a54f041409d425184a208140e646198d321c1430c52a588aa00c226ec4dd08a615d294fc1df0399439e25c90e6a4fb4a1c96c51b983f646e493e5299847e473294bd17924a91e6e32091bc8d771aec2df80c70f361d32949c4d726014a26353932325120a2a943c027005605c28a3c4450b0a451a942c67125071b8c3a94781858a08fc3c0826aa3171c840fd918b24fb18fc8de462185ca188293dc35907a1497692e820c8cdf1af4337412d808e04b293bc6092761498e0aa93a487d310841f45249829a4b5a535c5b514d5475639d91d490ef1a5443b513f809a44fa20bc155082d47c611c91f0a48710f4960522f8e424b9a915c6a324ed2b662cd8ad8a03f1624917490d8e16243272bd01f1cad0eee17383ba9b8f013c6e34b5d86d22d7290dc0dd273d1e0e22987828427084c9bf520381de4e328edc15f25c9474e10e92e2834f167c0d349bf8b0226fa8cec3af2491464e3b59242901b1d7440651918876393a8a6c233253142560b393b688db1144236508b824a480a811c23127593f6e109927c9faf19cc9c2488b8d6a222a064c0d701913f56117927a9ee303749424e7781d24a0a503c693140d24162df922a91731c2c8a64865807a2192434c08d2339215e11392f28f8f1c348ed47bd885624123c9c03f10d10eee12083bb06f51e4617790948ee716d490d465b8b66158a1bbc24d075e0dda0bac23502e9151e11781ea8a8710ec81140678a86019c2a34625884a03a43b945d381ee02ea2a2c70b0c5d147e2168410880f14342e9840726721512203c50d0912101a20bc73306c9076612a82b323c106fe078912280c703d42a4400f81de103a005c063001639dc20f8e7b084239f400785f91c5a17b474080f11fa9018e0058e77083e39ec2108e7d001e17e471685ed1d02464c70b400f801639dc20f8e7b082a130c0058e77082e39e42108e7d082a003c6bf81630ab6147c740841f1fae39ea007c00b1cee105c73c84211cfa108c741841f1cf61054007803f046607642ad90f70a3e4642007ce3d001639dc2118e83082a003c7278e58801f189461581bf001639dc2108e7d08463a0c033806304c21e4400787c70c260c0c9538e648c4b002c73b841f1cf6105495c41d9801639dc20f8e7b084239f42118e8302d2059c99e83d8837f10540058e77083e39ec261800b1cee107c73d80fb01ee38b47b88c2a82471e4c42b40ad82ce06f2005ce171fb639e420d8e7d001613cc6bf400b9fb639e420c8e7b083639f40df85f91c5a17cc73f85d1083a3a0c0338063082a05fc0058e3d259630ac9e3862500ce1e74056825d25f20bec09140ad8f1e08cc312806700c6105493480ad05f6115c0f7802f2745002e00581be80d319c4340828680173f6c73c84191cf6002c23880f7082a12fa005cfdb1cf2106473d841b1cfa17cc73f85f91c5a05fc2e8806700c630ac32d825d278e1074741841b1cfa019c03180690f1e43bc93480a70606002c73281d90c264a9a32dcfdb1cf2) (ReplayFast.packedGroup 6 0x19944f046d797064ca441e8fb1143e2a540f883a503aa3e0a332c83d1f62287c34f83a90b12199444b87470a7e1b443668a950ac248a43be8a5d115e209a332d165114a158c2b086650dae1d32689c6b522b520f64ad8957107a2a5438782eb10620eb49148a5d078e0f0c5c68ad10e4e0da48ea8799254e479a41ed3b9169252645c487d515a20f0c52e86bf107a0afc97c809524e120f617d8fb1265e07d4a4c8b890faa2b441e18a5d0d5e1c1c50f83a50d3e278454e86e30dde1c443928b63170e04c42dd840522b6219c436885f0eee20f43a394970a3215fc591853d03fe13f45c183e721711f563838fb1143e0e9417d869f05e21f5439389e122ba1d1ca4b857f0b122c8c54e875524aa2dc49838a5d0b8e19c45c3949b018e2d8c4868889080a4cbc5c181d51a254576357889f112e1f64435916522122dc4a4d81f522ba2974a018b6324ea2e1a8aec6af047e4572a4dc72727f2141aa4cc68104a629741e1925515a1196e224865a9f6320544f08fb116e2472454a8b890b121a4c448904b912e45948844fb1a3922a544f083a715a23ec45c1860d17120ebca4c875d171a412c99090fb14ba034ca198b48a9330ebc7d88b830c1a0f141e18b8d14ba43ec82554978b221a74448518f8d7e463a8dbc3c3236d44262c491090ac611245a44fb1875e4ee47d8904aa21316d45a4504b858e1bc41268cb7227a2b448e48a9513c20e9c59189e10b222e245a484bb094240ec82583c30b3a15ac8848a5c9f633ec49dcc80d17193ec64f091c9152a0e9c126913d15a21a9c309895b12ae0b1c37b90df22d62e2452e8639170e194431f81fb1f614c3e39c93b8a1670f042df874c906f20dc224844316e251a459148378d6a101430490b310c220dc43388090a3618ec19b837a8f171ad420286090f1642cc8ab8829261e222aa4ac3bd077229749138ad09c6b1c3c01f803d0651341e683819f1c6946962e1875483af086c16587e30f86469400281d6a927190444553cf8dbe158286ed4930acd0ffe2da8449279e202442883ff0dbe159a3d9c44921ba1ecc47a90bd0ace1b7c72e549390aa1ee40d654918b2e113ca47848509721522a47c44f0b2e11f2a46c3ad0721522e345847ca9131f648a94d6d9a1217bc6b652ef8dce1b8c97754878d4e11f2a42c8b30262334aa41c3a113c13f767ee8d45052a3eba9e7c243279d4e869d08566a90316241d090e0a59f4b3c28d48aba4522c141d982d507821d34455919905ce2b741b483d0a8ff2a74532547d8c7e222a8d9c591236551ee2d890a68f6342f43bb87b106fd515e35880c724b212a4a2b5479875a0e32a3bc597218d20661b483b3103151d61e28aaea8e7337c87c8e471d3e1b2c73053d38262031c66e508788764f4a581c4d1210d2c06580876716050aa611481c90552081aa38c82d093515b637d83ed0ada05daa37c27b00c551b62ca93bb0bfa51ae0af8758989f313c0c48da4a8d34474306890d222a22e2453c8a72379519e05c92c904b20e42a32c02500fa04a2a31c3a310c5319e32081fb18cd101e20d8406861314fc1d281d506122272a30c4c90b5a3fbaa1fd43f051551063bc8f2ca8231a6ca08538582f64e12978c25725e1105e11284169137008c44d490d921a2b663858ad8a5d70ecc97550238e365102134c69b04d1071e0e3902290b71c1c42d544785aa511a431c69b04d2075443151858c822e527b3d185244136a66d48f671b66062462e543185ce50c48d8545fa5f61bbc2ba545d8cfe15d2429c853101519ae42788552332212c33583809f93170c7e45459810a5162a2dc1c9041d2a6e32186411535516603e84bea8af126442987daa8ab4b8409c517d877245f28d8c2e72361514e121837a87bb0f741fe47cd8f9a0b2aa25c70f09fa14041fa944aa8a305f46c353d58d3a4f5256ccad92239513e33f848494f312bc53c544d886a1412a25c12701115126a2489f70732264aa24c397073a268aa23c249050d14de3de8536a88b1ef42995443899e153c29985350dc61ef42814c538b0e314aa20c6b90b721d32a1fd3bf057150ee03f807d06e54c261ac943aa4b30b1492c4157849a4c2209ec15702794eb606385bf1aa5496e1ae925aa2fb0b9c9c893ad22f950f61bd9185a30a1d1aa1dc1f506710c263f48308a31b1afc8c6466f87861824337543980fa0b7aa1bc2f902d60e32a1ac165037950ce0638d3e86170c2c44e52eb85aa4baa991c2d5264550c60fd88070fde0ce2a17c02b02dd50b69708140a59f4b3c41d46258e5e0ce2259c4b30c49465e43a9197237950ae15a822d230550a694681bf09054d863b3923e8cdf07ec33752eb84924baa96bc5c725ad45f69b08382a29304c42d8914922fa15829c5c24108864e2aa13c22d041943163368669218a0e0aa12c67f21614e461dc82e7274147368cf8176a35f0e74120869727211a4634882c504d246bc8e653f78e524fdaa11c08f27d150860c1826ca6a71ae41e085bf26a61d32a0fd19f02dd50763c9834ca8370ba41b4834ea83312743b953cf88924f3aa0bc727282b172c3aa54138d020a2a952c4dd254a15d29f1c2e127c550463208268a2bb0b148ae540f8f964ca410453dd8e4e0eb43cc8831227604349474b7f81060dac9ee470d8c962dfa0f3c70d03ce0ca2a06c8031505480e1149202a817)) (q (ReplayFast.packedGroup 6 0x13445a985c116d225cc4b78591165e24345c981d5115a09440cc88af25f20ad433882d7079a2e6444481f3080a3c8a457c20500620fc41f2851f0822020405148ad90d206fc983847f25f20fc49654251915a52441f88031040a094415a82d703e522b6338933b25f20f34059832d17f6060c67d48a5944e075441b8b9f0f622d4c35c85c116d21c6c8d3886b0c360f9ca488b990ce2456c0fa92f88d7720dc5cf8a270d3e1ec45a985c116d227ac1d4902311521ddc3a38591165e24343228b9302da1aec5539229075a299406994328d7720dc5cf87b10b822da45a99023115a21ac3e891a7144e27ac35c871b03aa186c1f394910ce219e435d8a6525f207d48ad8b988d7708fca1086ba910319140b5816d07164ca444d803090fb031c669486f920a205456e47b1a77620dc5cf887d13d6447459785910f62398c22a886f11020ebc8e49057074e2a9a440c16f021a041ca2147b1906e2e7c43e89eb223a2cbc2c88b690e362c0c22a8b530d7221bc4408b0507820e84859935311521b4c3d8488182d62054440486f965e27ac4378a2691032da456e8141262d21f62df8b5290df029405c8ca8907b090c1d0837e906f20dc33f85c3216120de2e18b0286f71d24393837b10a220b441b8b6916a6489c3aa875314ca167c2e186ab17322de420280c70892126a41bc727101b17143aa47f5872a0e841d48b052782289a3f9c72707362a9c38782e90f320da495383268eff1124a3090f509351bf6065840f24711b3644b916518a50ce65cc910b21621d549548a650cfe1aac37886ef0e221c9456e8b5316d207ec436886710de42f43bb877f0fea0ce45828899058e2a9c51389eb0a7e16242bf857516f10ce61db82e722a646c419c82c1072a49ea1bdcb9f0eaa167c2e285c316d22de45a982a189924da2135c4d10af9003e1358ad1114a1fcc0078afb13c20e841218a8310121f6443593b916920a941bd8b4916e24fe45c48b8716c61b1c445426b84d620f452e426b93c2003c57d83a12442212c451826b143e0dec5b8880d171a0a8487d86ed15390a864f0800f15f60e84591869d0b22525c3a38a950e0a4bac5c1426ba772003c57d89e10fe644dc42588a310121f441bd8b7109a21a7c12083a104d62c8c2c89497271a1d1c54a86fd0da21b3436987051706183497b8ad1054229741628b88854327840078afb07420dec5b887390d7e2a7488587510de2167c5b18b87106e2d22135c00f15f627843f991371096228c404886b0fb21f4434f824107420dec5b882a10f6e113c88e85990f46167c5b1890d16922e0c382874711022974913887d15a20b9c09890e5035202f40c1826b05820ad2440c7f324b22e2243ec1f5170e21b638f8d12907b003c57d82430fe621d440487d91692031c35e82a703f62e1a3f9c00f11022bea3eec72128611f6e2da85628c6f090c15291ad06fd0eee36d86cf0daa1b7486b437b93c20a843be91088543003c57d837b07362a54387839f143e20345c683bb05422b44174836916ba1c9c1a781df03ca0822150c00f15f60eec52e8243101a2e34a4a8b8910da1f6c5c386b1237a07ec36382a08777003c57d880d171a52541bd839f143e0e5443e87f305aa092454e922707a2463c388930915a10dee4068b8d0776287c41e8a5d0492463c0fa88af10fa2e24436880b001e2beca4a8a9d06f61b8c3888b8721d6199c31b87dd0c7a4b545c148af907a22964528a5c907b21f4405800f15f620f4a2943bb90fa202c0078afb04820dec1dd8a5d107b0efc41e43bb901621f40078afb04820dec4528ad1077620f2452d227277121f60078afb2906003c57d887d1103203441e487d801e2bec1738ad1101a2e344059227247a297241ed49517191dbe1cf869f0482202c45085890e8e1b4c1c0435b81f606f2161c249231d003e00782c3248e2a5400782c3071e297489d8ad1170e07ec96c820f107a3ec450f835b1f5918ee3878857040e08ac192435b87462782161c00f058649cc9dc42c3914a22743f7889f10d61f641d68a95001e20f47d88a1f12b2255452e823f101a2e349368ad1170e0b8c0fd86b7237a1c8443e82a1067218ec111841d0ede0b0c1ad88810f0922961d68a9513c2003c7d88a1f292e14fc59185890c8a2dc2413c2f704ae44c23ead3a901651f4e178870f06d20eb419246d781f20b7a332ce550a7d003e9dc89e1107a3ec450f8b890dae29741d48827152a19940078b4921421f5406383871a7d199636b8827152a29745c4866516e220f47d88a1f24762d242bf92590fa614fa007cad11f62287c36b8b8914ba0b1441e8b63116604c472d800f19aa031c5a448278cca2dc44f08fb1143e0ea441e895b12ae1c3c41883ad0d02458c3a88ad111664c0c5b146d7a45219945b894030d7e094c5c48fb1152a229436b82bb056e21a49978826914b094c3ea8b48904f2d8c41e8fb1143e2b444598131185a396c1308e3e8daf19945b8940316c61afc129816d107a0b5c9138b8716924be456888b3080a082c0988e87005e104a332c665171a15747d88a1f104e2c8c4f085890dae0eb454a904b0a7d1b5e7d88a1f13c20ea441e93290dae4f749148ad114ba2e1c10791f68daf22949948fb10dae1a8c1fd92d0914b1c3c38586d6904f15742c28457107a3ec450f89e1259216749f646658b6e) (ReplayFast.packedGroup 6 0x299c35d840f22620ef458347518cf61a147b982c88aa70f345cd860d172a19045ee822112ea25e4043841508720b245f6829101d240d40a68ba7254e154c8af474d8c1a194238ec12d0d0a44f4583860d172a2e6c32086510e371c745f247198c1a2e545cd86850ce60da4328812d26922aa43208bd3179207541e583cf050f0a1c51446bb974a2f9c14b8bdc8d2308fc34845e58d7617942f190928da71da43b5812c8d773d8c2ef8f5c8ccf2aac54f8641154919963879405229d197e3b389ee8b271d9c55545418eb61d74096453fa6c2464c007402f805e1032185c30b0e8d14ee0b9816f09a2009c95244d7a13235c4245908e82471c9426b853a8153062405481230b2514ee02780530a751296498892f00610dee1bd853f0a82129232dc5bd0b7e2ce2252c4a50b5316a45b544a5a47e167c252870f07bd12964bb897b0b3e129426b90c927f6208a252c59f09ae16542a7850109fa0ce4a2243df89a2157c2ca8b030a9e129428084ff0e160f7a2d4c5bb16a9160e0528b308abf16549dd45418eb604b229fc37b160e16fc57644a58a9e4a4c9b7875928da14cc03e911687bf153c439929309ae0f7c042842b0eb24bbc280437b86f64fe42cf84a50b5616ec2558b60896719fc58144aba84a2c0a252c4a50b522ce2252cb470b3e24c44978b391392208c88592a90eaa0a6c52580bf11661bbc1d783c302623f249648a0b185a0294587437b86f64fe4578437b8b762bb219cc10524990046029801084a303d407e92cc836b0baca3c412d93d609440da812d06f62de4255911d165d04b61bd8b7909562cbc227812d160a069c4f584b30a7e0ce42e38b53094a299485080c71aa234241e187a715ba0bc439387f506a20f2c6a244a586f62de419c812d160a25bc4b981a713d614fc25284b302da05ac3e084ab165e113c35f922904a645ac87d92f9154e1a8c51387931726075479387ab103d14fe2c78250896725bc1bd8b7912e604b458284ab165e4c4486344ab8956289c22b812d160a0dec5bc825112e625bc2598823094a4b244f5858d014a06d41d48c890cca0eb455344b393d609440968b05034e06d42558a2713d60294128858d08ae17445a984bb093e327c8688f5c8957115c0968b0506f62de412884a5239212ac56e89eb0b1a0ebc9909437036a12cc29f81a71eaa41049f493271922061c6fb453f825a2c144f591c9154e0e9c81f44b3825a2c1416386f1078a0f0ca3f8b9e895704b440a8b04894b09442d58b52825b04b419c42a78a724b14153444b8442466a096c37b16f204b453286bf0ea22da49138add05ce0ee45a9844b03ea14e43f8886b10da2e62225cb53089602f4128837b16f204b453286bf0ea22da42d4922715ba04c492782e707720afc5cc823d080a0e0c403880b10721edc28c85e30351112e5a9825106f62de40968a650d7e1d445b485a9244e2b7409883b90896199c33681ad0f6a20b424d84051731112e128837b16f204b453286bf0ea22da42d4922715ba07e609882e707724392096c37b16f2090c1de844b10121f6409687510d562d4c5cc80c70a7e0a9c0fd8adc825b112c4038839101220b43ec83bd048609444b8896d16d22d4c35e80c7054a0a9c5cc8215018e1af438f840503f204b2225c87515ba14fc43a8add077a090c1bf83950fe504b62d5849909361294255844b088e04b428d8519099a1504259453f86f64fdc5bc437b8cb61df445083390aba09442e8853f0abe2c141bd85cb0535157e32d8855109627ac1d083390aba09442e8941724422b7229fc65b10aa212c19c89eb0e4a14fc58283a1150651fa29fc3390e4a196c3be88a112e625bc1bd853f154e1c3c8a7453f8cb61df4450837b067209444f585830a7e289c54e9297058e157c56e465b84a2196c2d18b528cb709444f58583240118e60ad925e8abf29941e1829b173218e40d38fc68673464c128c9eb001e09445bc855f160a0ce42db83a10b12197a2afc00f04a2157c56e865b154e1ace1d69235227644f4083928e8cb7157c56e800f04a22de419c89eb0b121acc5828815144e14fc44b91650cb62d4a359c339001e09445bc839b1c8a212c45883390782003c1288b790b6e1aec3a686b317311aee19c87191731157e007833916a6241445488f504a22de432d800f04a22de42c489ea86f70e541d683af154e289c4f5869f0e0e16243a34339973e003c1bd833915ba167c2e2855f16d204c41288b7909922e645a98449080a450c2b346b9846a0b7a1bec69f07521d1a128c595106e2e7c3d8859f0b822da438d8b530d72094458290b3115242f44f583c1217e0e843108a2706fa20f49f28aa70dbe1b4c4558a6484a3134441b8b9f0f622d4c2e089eb04a221bc45487770d7605b44528b2f049a25cc4b783af110122965b48b5310de22a43bb8591292e2a9c40a922915ba22cc53280d327a51aee1d89477154e525c597425193d625cc4b78a2707520944382870717262a9c56c8b2f0b221aec1d688f28d77289c4f58b2f014a4b241d68c8684a327ac51383a90d3e20dc5cf87b116a625bc35d83c7078a299456e825324524f7c89e8aa702da05ac128853f113e1de44528b2f2592110c052866508ca06bc0ca849d18664e9c30248a58f62170448688a5172509463d88573154e20dc5cf83c515ba0f1c5328a2713d6))) (q (q (ReplayFast.packedGroup 6 0xc0c6c4815f0eb23892158c0491ca643ac721804519be0ab473082b104c221a461a42b18092394c747802f0ce24b0c46788c511a20f1446a868f0e4a234c3b886431d55076621583dc805f011466f80491ca64b0c5d88baf03b2020401782b105660f84346402f83b201fc04080491ca64b0c017820883b3011466f80491ca64b0c0ec89ee8d9327ac3648e6093df032c0148027279210320ecc04519be01247298bb1175e076406649eb808a337c02492031ca52786019804526e1265e3648427206925c60bd8d89020e38924b7c229069925b627284f50df509ce139909092b70c0c6f64959936a1d9c4db49578dce1b8c2ca85c328ba4bea4aac95520fa122c83c49558922123483b4905871605ca47cc1670bad23de369800e87d314441f448b1847245da457c511224d08ee107823a915b1b149a6405f8dda19ec2a0805e91571b1409648a98bbe003a452c15903792206396812c90eb0854131829525fd1fd62f887f490df17140de4863829e01aa42cc5910b122c3241ec5f9107921260ac925e907b03ec05648378bd617bc280480181e606f23fac15f06b51fce07d84c28fb7058c3ecc4390ab51d3687884808e3b057c0de471b88ea174a2c5c58b13791c6607681bc8def03cca1a46e5855a4c72333c6ed0c2319ec3a942d181d21b2c168405f8ea6017a307c2651fb5046e320863f0259017e3a6860d0fb620f408d86110c1e1c6c02f83b90786291453b8b010dca216431f8b068c230ee457f411b8c1e20f43ed871b0d0a1bdc306861107160ebc0f8874d02362a7c38c885882371f6c41e83c30d0a1bdc898838b075e183c38d805f0cf6183408d83330fb21fd447c8a350cce21245d988010e3a0aea3ecc83d0fb60cc419983c30d0a1bdc89886110c1e18341c583af03e2017c1ae897f130629a451581d517522f2c19c871d10021fca08dc6110c1e18340f8871b179a2f8433381d502351d460268051057d1b9633d868521d64dec15b460f8e9a1c6c3ed861100be183c107883d0e322122307c71b00be19ec34286f70dca183c15b90eb0652017c33d87db0d0a0adc3ec883d0e361c645f08333106d183e38d805f0cf61a1437b86e510020b5415f8751009a0ca438c874d0c1e2f1a42ccbe126b20ccc9b78bb290932f841988bd4907b017c570876715bd1f6e30687190fb520de19c8bb290031844114820a8feb38d447b460f807a18443078095020e00c23f9c71b00be19ec34282b921d61f6438c93588fb719445f347d98c221f06116820a8f6b0e9c1cd89b88f1b1e344cb47b18fb628a23d3ca670ece29a238dc05f0f4e1d3438c8bd50e361ed43d887c08f6b1c6c3a6871900be1e9c5ea853f0f6a1f063b38b9d15c207ec53447b58e9a2f9402f87a70f6a1e343e0859b0fb21f6e3b38a2a8fb319ec342867305aa50fa3e0c74d17ca1d145f8471b8e9a1c6402f87a717aa2e6c56f81fb14ce1ed4583871b0f6319ec34287b08f6b19ec34286f722aa1ec61e482b68e331c64306812d230a2e6a3d3c61126610f665ca83d915511e361cf83a91371046e306811b14451d4630686110e011a0e4d3858915210d8e89a837c864f11243ed411b94561904512405f80be046c30686510e3214fc5f787670e32183c2ab854f08162fac5ce8b6d080a2d5a02fc11b0c1a14f43a8805f064e0dac1b4836d0ca214fc32f80410c1a183c1b1808103760ff42cd935086c71a0c37a8363174e13e43c3915917e215ec9d985910b120fd458f43638dea1b9408c83630b3614021b1cbc725222e840c3817b17ca0f2c5e44327864e017c29e875102361bd430686110c1e1b94328853f0f1a14041b1859b0f4e07ba1b1d3590b250c9e02f853d0dea1bdc30686110c1e1b9429f935b06c60ca419385010766166c0f687a7810e0ff21b1c60d0ca214f43a8805f09f22fc429f928b0082046c3418bdf0cbe4d142c48bc916fa398c3d3405f82361d9c02f836905f61d44197874d17d22f8429f842102aa0d8c2e88801109215323c6d36f26b5017e3a8878d00be14fa3c6c53d0dda1bd437b860d0dca4d24196835326de140a3a8c7190235017e5e885d10a7a0cbc30687510ca22f845e98bdf043a26045f481550842017c895475182361bd430686e50ca2164c32f83a70a062f949d58bc68e331c6432587358c7e2e7238cc60d17222e5a380c22f03d9154e264878c87b307545144287a746201a08dc60d172a2e6c34286730c22154c08d913d160e1c641ec836b06d21c040f782868e331c64342811b227a2c1c3068b9517361bdc30886e505ae0b540f68a290e020c945548397179d1c66342811b227a2c1c3068b9517361bb437b86110e3228a43809347069d1c061ac8369025a2aa43808641072e0b9443147198e9a1a1408d913d160e18345ca8b9b0dda0b6c164941b155204b41cd864117c9046e3068651072a154c3068b9512ea25e44bb8b9b0dee1d441ac83690e320f24096934915521c4c380864117a6074c5ee81d501ca28a41638b0713da0b949a886990afe1d1c185889f113a046c8d388591f32185c21087348ea3154c3068b9512f625dc5cd86ed0dee0d44096864117922f9c0cc8ba5178e1c7608693868d7708a41eb45538c1a2e544bd897717361bb434286f7035e1c6438e83cd06a20d3c0ac874d025a19045ef8be117ce154c3a8807f0406) (ReplayFast.packedGroup 6 0x5400d82e11c6a1c3ca0283c900f202dc00c802f040e01543098017007600fc03d8657007a0b9c46b891907ba2c0432081fb18ce3db41308f9e807b005401780c280370054017801b00ee00f403a8015005e015438286990a8202dc02088eb1226090ca1e83a11181010600d803d00ea01543828699016e01041cf8241287a1d9c1db88e28083006c01e807500aa1c1434c80b700821d1c44b876721a646c4471404180ea0e541d088b7002a1c3ca0286f1007600fc3a986710d020a3200dc07500360d6400a802f00aa02dc473890f076e04b48c5896a807b1d1400a802f018601d400d8359016e00f447383b70fba25aa01ec57f0ece155403a871700aa1c1430380150e1e00f402091b10f26201a03ac01712321d9c48b401b802a00bc02a87050d32005c05b803d007e0c8c1ca807511ae23ec48c801b0e8e227c435879b1601006e00d801480eb005401f803d06460ecc1ca80550e0a1a643138075016e127c00a802f076e030e48780778ece241a03ac01b2879015600a870f007e010403c807b00ea1d9c02a896480eb258400a870f007e010403c807b00ab1964317401b8afe075a00bc3e1002b015405b8017060e01d400d801508c101d601f80410c5e4a143164015860e005c00a8767018e24ca00dc01b002d005600a8075016e032c6aa801900f202dc104801500ea032c45d803d007e348c68b8cc705260c141818d311a920f2469e401b84fe259431f896a802f005c46489610c3a04b200bc8c912c21a643038019002a005c00d84a5016e238c02a807900f623442e8840d0caa259c0968077127e02a6392880c80ef1c4c45d870700ee005403a80b7019600f401d803f11161014433886b193637f46b28f8f0eee0bf418280c5018621e43a384c9015123463698950919301dc48f803f03fd01de03b892f0ece24ca03bc077016e127e47184618ece239a183c07900f6196203bc6bd088601d403d8457097e005405b80cb117600f401d803f0082127c0638d59180a345465f88c908c20c1418183071a7201dc2cf8497228a20a203bc055255201dc03c8372919f1dac466c767001d127e250849f12a21af402a80c7119a259c2cf85c50b8624fc4a484050b0a1dfa466c07500f6115c25f8015016e032c01d801b0082103430f845b1816122460148c9807601046ac845f1809231e3458480918b0b1494c40558a820152461c199033e38aa45dc8ed0ece23c22b2c4c90ac9221639391a88f272214282477182f630ea13fc61d04fd1b26384921e8c4f02dc121824111850fae1f5900f060a378230fc9551ab235742448d568c3b192c32089668aab02dc47144bd8e1e43321f5c2ff12b50f8601e803f0e1e0eb486643dd87660eb446343178bda11fa159c7310e5e427a158c4d10b2a15ea05bc541016d09fe321895e816f02dc02ac05512ed02de05b8a9d00ee00f4020807b0dc609fa05bc03d00822a7488586e30dde02dc2f3850284ff1bbc392855b0a05081634e914683af00f4020870f1c6a03ae37c8504816f00f402080ab8dc61bbc282408d8df2140a02ed33f0ac1016e0a88dda80b3082c15f40578e521c3c174930e80ab1d9c4bf402f85d20da471a400780a20134345867f057d00162de85bf124d000e2db85bf1251000602480452586394c66f802f0002000c61a8005000e1a8c3c993351c863aac0218e6104c2234446686c90c2a3a7c2378e94808703bc9db4007808a337c96180071d3e03c488b4007800e3aac3648042800f001c0028003186a0004017804519be0124729822d0c3a187c74a8e4308b623241308e6101de0b7a021c005000630d44688921014a22ea003c005000630d40248e5325861e4c99a8e431d561b244b189210c2a0acc1ee8e94800b000c61a802f0092394c96186a70d4a4cd47558005085a0acc74f86c91241001601786a50d4e011466f92c307ba3a5400292951d3d001696180491ca600bc35293351d561a9c0018c350d92116c4904003800201149ba8cde8003011466f8001186a03ac0024001800209740eb8055065e011466f80491ca60ab4730802f000e000c02c805d00b60984721932f0f260bec18b831f0c26189c7388d891d2a440492487f9014a0faa002c00104ba011466f808d21e100060eb802f008a337c0008c3501d6023414182b1016d00060eb8055065e011466f80491ca60ab47308291005e0014000805700b2016c16592ff0fc61f843fd87c30f1e02ac0218d8902f638e41e58e712202474c17d8e4304fe4cba021d2c30566115c0248e5300aa080c102804519be010c01e83e11d3e03c404484bd081a10442aa80290e5249fa1f0c45d08b63a9c27c8e94856710b42158e9f08b63a520ebc0491ca60154101804519be0ab473082910002016c740940f03ae0acc61a92ff030e3624712833d820e02540b742b38092394c0228cdf055a39840eb93bf05630124729804519be0ab4730802f0cf219c45d88baf06aa1a9c74f86cb11a1075e017804519be0124729825d04be098c7218c350f261a8c19e4055808a337c0248e53055a00bc33c90eb0562015414280eb011a223202ac2b104ba0124729804519be0ab47308291005e000402d8283186a015471c8e2525fe02544b883af02dd0156158825d0092394c8758e43008a337c1568e610522015402b805900ba0ecc1e581d71ce2)) (q (ReplayFast.packedGroup 6 0x6646c04bcf832606647484bcd832a32f25e5c293052e32d25e4c6cb19452f1e3658e0297671c9c174834e909b00e44264bb1879e0c947ea8279004e4f9a4b9c36f12e50c5638783150df52ebe5d78fcf04363dfa5d7c21d04423dda10ccbaf0432088c10a8faa84332ebc7ca82191fa12ebe10b822504423e7a5d4c301060a3dea294c21d0a512e9e1568ba58452081a4aac2f112a921fe575818110fd2bae8da8d949577386475a819319d529266718e1103423b023eecb4515d629243ee8aba9743117422d8d5a93731d6c4f649b185d626c44dc875b136d2e7e1f88030854f07ec2dd8405054d26c617482eb135226bc17682ef1742266c5cf89b301522c041078141136207ec0988e4a973f0bac3b589b4935f0ba45cf8ba507820ee44d74ba585d22e7c4cc8ba18de22a724ccc3bd077226625cfc2e905d61bc44d483c3078a266c54e89b8973313248bf94608d7303d435c43e182ca03ec1f04b93899216c42b04b9184921834352868c8a731a2c34085c328bd0a9e06386bd0a720a9c3f8866d28e12e360a381030602048213ac275171307140f54b878dd21be427e4b83829e054c0aa8da496f300940654b71812a026c15d4b6981da4bcc205499193224a9a5b1c479252126464c8833896bb1784083815f0eb247244b14b53a5c24c4a5a4c0bf06ba04b2597c083287123c6478898a9647339c75781931c29096e015802504b52c366cb8eb502f63102582cc690f151b2617186c88397072c1054aff9d7e064c67a4afb805604a2572c0ef01111f466248f1b0312367a360c04f00a20d32232c85110aa1de43e8884b08ca4e3436091ae95c70144116808895bf0b641eb4ad9830e06046d942659bee410464881871bee41047c5826515b12b762db85bf138d27162d785b313892a9e6448deb02f63d223f5c3c1154d1b2636487eb216d2b66182898495a7020404382de805f00bc92b8af8805f00bc57284a915c523b64768d0f04c22ffa568c6c71fed2ac6202877e954f2b4c1dc8afc8ea319e43388750948b0ef41e38ab0946f29141e28a368007000c59e46159eae18547a64177863a4ecc0bb4aa59c4a064c67b4a9f878e28b254acf83200a0c0c6f1456f8ade05c20f6c2ed03d92a4622490e087070b9c6b583829507017c37d4a658c7e09a252ec10702e128d66f583031f0d289e40a9322944b4be404a82be944702148f44a21846608e41944a1f8ed62aa2505d44d0a0127be2a7800e93d708d4118828493af056496f93c90111269e4c4832505da081a4cbc03301c245d24c8c30726dd0f762bf89bf1632115c2c883dc931b1b2c07484b490ef1824202887693130ba4192497f8446265a4bbc17527612346378873911a125ce1e8822f0649099664882651f150fde11393c281fb03f499e83f7098525c6094802b03d525ae48983e492cf00cc01b8039006a36fc60884791b712596857905892c7023c0b74961886612fa2fed4590bf9257e20285bb1ac525761d08a82802b05240a78d86802300540084823802a208a29dc0150a75256e00a944a85e700541794955802a47524a9c01527bd254600a90e6929b00546e34791802a1e420bac01502e9252600a90d8927f00549884933802a440a497c01521510b6600a82d8924300547f6491f802a465248cc01521bd245e00a90aa91e7005447948ef802a23ba226c0150899244e00a9132921f00548824907802a43da018c0150061022600a808891f71cec39c8172915f052445748f193122644535898c91db098c12f8bfa91d70a2c127824d02dd18a6382862891cf1cdc97146f58dea1bbc37986e72859238e35f820891af489c10448d58b56515a2a9c6b50aa51e0635887808c5b041c31648d38786436a17ec16705f9199617586648eff16b43bf4637877a18da1efc5c107bd1ece1de87b291a31c2ca3443098e0e0c22384c70928c51dde3918776807b012c01e4079894201e2456c49d115923262d892228fbb0edc3ee4635828a18d2021c2ad00851e663938798826f0bd409b48c18e1e479a45dc70f1add22de3878b5c901b1c3c97b43258e1e0c92195c70f0655000602380008247171c091479b8e1e45323c9c2d704060ad23c0c6970f011dde26491488ec71ab48dc4695878e4eb232bc69517ad1956124918c8c83005421e8237232918d6081811c8c5b057c3ac922902dd189e1d483a5134d187600a83fb09aa44cc22680af09091556264851b178620b441d411186ae0d3c08892bc895f44644b64495892a260c4ae876d12f5125624a87630eca25ca251c199033e38ca24fc103028a4ac2060c4430946030424b4495801e1d844a944619d36122c74f43298e1e0ca220ec15b27260d2c09c813f0a5e4b82206c419084a325a183c2e9060d0a9606386b10936126433686cb05490f8600a908687bb26fc9e889d6860f1ca491b403d883a00f217ed15f0ab5005e00b85910b0a276a146c94d0b1222fa13fc14d06060d7a0fec21b052607f20ebd0c10f5a13fa062c08f0ad605c2061c08100fe196205bc6352356125203dc34d14420d4203cc4430d5e125203bc0e9224d01d614b82951f7101566968d1f05263542020c2d524a20ad48758068807f036c0708c08807b00dc93c403b8e1e0bbc195402f895e1284575401b802a013c8d04019a0ce323c22d905c802f270c2c48b1c802b) (q (ReplayFast.packedGroup 6 0x1a9c13b868c8ee31dc47574e6b8fb6398e279847e910f221c5ed8183181911b60c4818b187d07b60f6846d0f21395647886450b9538764028e1c97e333e45f88f029c373bdc625cda1030e312a678c6a705151c3638689e297e30a747674be78ce2513a072c0e517cd2f7e33f867101f603cc70d920e97932f7c75d4ae59c3e33c40cf8efa82eb0f541e980f502e923c647885e7119d23c65f88737119e170c2f785590aae2f241ea8ae5009e4e549539219124200ac087805f246a49b4393854709c60f4c8f8854512b2278c4788767002e0e7c82c4ae587a62b9455d4bc9919e155c2ac85ef1ba6395441a8e4f179120d69bb8921106939565f883d49c9b313475f4e45a4aa19ec4064c699d52345483a4bc997921b146348c4b03063c725e4cc691e1e060c62140df81be1b1c5e44e43a44e348a71ccaeb157536e6039806f0ab535963638d6497e3233c2ab855900be2fc47218e391b71390e027921927262484936880d076936e65f883cd157526fe6dc89e3137d36e603a86c51b71016691386bf00b13876055875294f329e45fa4e0d8bde4aba6e9c4390bda288e511855a9b232acc1eb4bf1919e17bc2f685571b212f1e5f886c7178d36461eb8ab31da929e653c86c71ba52b9611a8ae499db38346c84c5199da3ada591cb231c3a2f7c628407580ea3aea71ccae505ae391a71ac27b106938363658e0c80eb01d47874e1d8d962c8a706c6c5200136467fa86c7213531463658eba97b7314475f407582fe366202ac07500aa36447f348ada69a22b43638bda97eb3d845fa43dd958a0f724dfcdd31d85162e0bf81851b290f764df858b07b937c671b819f1a11374e6e98f02991b32340bd8df09c0711746154dfd9e1a065c70e48c78cf2231a04fc451013d32ae1759466989b31347018ef298df063461b4c4d830a37f20e5d0eb03960ca2613cc271c1a05ec655470d8b1e1c32609cc4d18de060c0bf8c12991735bc0664b2599162c926f6cda102f6312a6e7c3a71bd92f5e5eb8d0c9b673aec6cc817b1885330e6d98cc298df31bc0bd8dce9c5707b48884e1b89d64aca5cfc44d173e25aa0f6c1ed0645364614e8f9a963315ac2ce4ac58b1e16442c48b18827b1e448884105820a04f2389c7150e2e1c4c5624bdd808e2f7257fcaff1c45238e0e188e298a3221c6ce4aeb82ba314243fc87f15d64fc46c647718ee236426facc3d02f6364a6f6ca991c35322e6fa8c8b02f637b270dc3a114e9385604392be9c07060c61f4e018d4a432a6fec181188d26ce619817b1b0d26864d0839b136537964db839b1349315e62b81891eb9374e0ca8e2680eb01d402a4dcb979a06646d94c1f983e060c7004da382f605fc64c4c4d9e6a31346d14db182a244a262fc02703dd1a16385860d09e6317c31846738ce61a141454c5f82c6448494d896c98b700740b74c518e6e04ec90c872725c1028e05180b4984719dc9124c178ce2504a607cc1718a2316c607818d1b61305e60b818102fa06146114c179e8e05fc0c18c1698b7062c9c28c5a98a331449c28da6964b3d2c6da818718bd192e32586431649371e39b83ed283d36e66dc8ec293c7278c9ab442f885e10426ddc6a7090536e64438e0d184f05fc0c18c269b6705ec0bf8c08989b06246264da58312317a6bac24126e535be0138097269d35ae35f91828ec7090c3b14a9b9cca401419b8fa095332a6c3258a9892d725ac0184d1d9ad634746f283031f0935ae68e830105fe36ea1f5c3eb1f1135966e58fcb06063dd268ecf7d1bb20c148034049809601240228d1c983710f48b94343806a00e40198c1a85930d0c37d8685059135760ca81931a9d2f760258bdc94f33b4c0ca8e14895329ec2548a7897af2f5c6b9819d032e3a42608c211041a086201bc035006e00cc6084d579c4e065c78f4d0d9a1a355c71d4d5b885e42b26accea1032a41aa6abc19f1ead0b2615d82c89a6334c48088e89066a3ed2698cd311cd60cc47264d3186660cdc7d34d1586660cdc7d44abb95763452075c6e901d534ae33c948a9a471c9c03d4ccd808e3332676cced0326386a68fce251a2f066c6644cd999b2128c7444bfb8922406a072c0e517f5345675a8ce3033e38425f3cbe717f5344e0ca81971e012f9e0748be699c308741128f78999b01240228ccc8c2b18547904cd180a208a40444cc786020c0c71e4cbf9a6a06546684cb5808a3372651c4c922f9326e769819f1c29016e5c1805a991f38840ca8efc8e1b1c340074c87953a391a572c04d15c931ce6cc86c51b412aee55d8199032a332251fc3b9147d31ae11782350645039e69586c51a61037e63986c518d5036606c80e701bd319e6338d0481cf038c06e8bf881bf315c06b8d0481b3037c07380d9180931a676186c51d75319e2518f50820306640c98e8d185a04047444c038326065c6974bfb9ee239dc695470d8c861c325facf330d8a3ce25f8cdd30d8a372a5e8cbf519b24f5c66e4bcd97a22f346574bef845e08d4194403d9996338401e8cd697db33f471581a11e6d2fae46181931cb5260e2a0876713052fa66d68d83032632fa15cccb11b1a064c6ba425584aa478415c4be781b634125f2c41921192f86029842b01112f7e67881931c3d2f760228cd6915f00dc02388ae97af066c0c98eaa97ab066c0c98d8897a7064c61a4bd18326) (ReplayFast.packedGroup 6 0x240b190951002442c2ab832b01e602d48688027004a0c74700812906de19443cc81e504750cae40290b0836f036427784f3001205a40bacbe7216105a600480d909de06dc84a817502d20c5e953832a836f002406c84f509e60c5c8c481b6862f002406c84ef02c63b54083875911320ae662d853a82d310f492180c302d106de21e90cb0ca105d621c929481cf05d484240d9801206dc06c8009086a0c5c15c846908ea442c9ba826f01ce018c3dd859902e5127e21e8e4e88d3036418b88cf01ea4ddc05d85590aae248215cc0090c5e115c06c8317086a10bc3c885d708e211a415c80f509bd0ae657f82b9149231440bf8dfd093e347a2ebc4350bad18be06c8317086a03d400487910f5a1804921929101cd0c5e21a80d9062e18bc946800916460cac047826f018602d218bc7db0872002406c8435062e4a3425f826f06551f6e00480d9086a1804921928d065518be23a862e8af316540b944df89be1eec2a444df811e05cc26f816e886b15e41e783cd00121d543789111216219fc338910b255243a484a86ef053603640b382fd0bea15d40b988ad04de11f421a912f117e0abc11787db1a3a34c43b38a6c8fb705cc3628ef70fb61d9c6f247db8fb631ca45fc56d18e61f6c7898dcf1ddd1f6e36287db03163bda456c1670aae20d22bcc57901b2002417e85f5115a023c2f087bb02e605bc22784de915b15e413788be8af30024885909501b24dd40799291016a0bf404985f50af222b457248bfa12a3b52318c1e10c611f6e3628f1c862f0af407b860081b3002439b80d9062e486480e8727021e1a3c33d8aeb0cf6138c2768be68f770ebc14d431781b20c5c2cd88ce862f002488587bb062e233c87c8600862f1eec06c800904de43f418b89048f7703640049095256642c21f2cc271ed236946da40d9801203640dbd2a92431036606c81b70fb6233c3d680090f2213ac2ab8e4f17ae1b141f28be90f7605ec4d947db836e03643d685d78012180446741b781b2059c07c85d700120364858867f0eaa1bbc2ba83cf079a1bc4888867122164aa487486e305361eb45058e4f02e606dc2b6891f045e18ac4f187671bca3bda2b6c767117d06de70d86c51a623c3c2c8856c82d312fc30040d98fb603643ed8009221605a431784eb14f206dc85089b3a16219c48a5890593c62f5a195c32b0d8e2f5a0b4c7db0012442c3aa92a921620f541eb86e30dde19fc0b48a0b0aea156c30084bf21f250ec1d6817315751f6e004842f2216425471782fd0bea155c3ed91f10cb208b48858755255242c4377867f0aea24144cd87bf00a924164568d310ada164402a908521323a742898a38915b1b2c3df8d2d1ffe06947f347db99da1d5485886ef0cfe15d43dfc767002d1eb621c8fc48f23442c72346778c02155c7e244f189e21d52317c4390be6288a2b6c767156913c685886f124950f966828f5f034238ca195cbed18064d7c73043179b520c5c9bf819713650c5e18b819b032e05fc6574317a6f206249be41758922359a073ca4917921b146ab40098e6e13c4004810701ce0c5c047817509e6058c0838129011e13bc15e8db90fb6028c2a49343100a19dc2b991c923990c5e073800909de13cc18b8e6a82eb170c0b840e781ce170c46740e78cce039c21e8e4f1c1a3642073c0e70e9e1bc400484f1020e05d4947890482eb002427a84f309e2041c0b1873702520c7c317817102e6467c8e486a881cf13c400484e501ce047645d817281cf002498f84f08013002494684f10f7e039c137817481cf13c4004808f0e6e039c2b585e70f5a0af470a8db9023a4fac27084ed25221524235842f07ca1e44a378279065632349e29255252e1c9c179867b0ad91e464568bcd07a90cae3c8832a979b1cdc9508e770bdb1d3c37d40e797d613c4004808f265a2f342f685ef09e24e9c0738bf497d72f342f785c309e20024047817302e2044c5f5946f23ad2fae1d783d482eb13c4004808f01722f342ab85ef0b8613c40048beb26ee05d25f5d2a1058e05ca5e6c009179a10e495c4bd18d4e441c0b94bcd979a00242788e1d086a38342ad816919192f3627882bd252200223dfc56b0bce172a004c4f10012233c2e18173250e3a7a3ddcc310326301231acd3d032639ca080c8d704150026080826f119e13c42e184b1279617b42f3928702e6174408e93a7001106de0db8bf481cf2fac0734101820213c48ef88ce836f037c0bd8bc6823b17bc17e4101919e17bc06c842f0bce170c2e88dd309e24e9c9438e9f0011036621e803d9c9e3642004c0d91caa2f345f5814b01ce35640db87bb0f7e1e3c3ce8101007a4a5c1e98235278a0bec31a811d00122f4201ec14b075a0ebc1e48547197e00f40ca8635060634426accdcb18312fae36586c71ab1039e72a8beb01cd3a7e8919125214201fc91386bf04a64d3a731c6c50d963f8272acd0d0d8a319a62fc6a518bd323664683d297fb038c07480dd17f90bde17b8030991b51bc1eb42a787860a9a4dfc08f070a05ba478cc8d1ea113c672a84f10bce17b42f788f1137e4a3473149bfa54e2aea137c43d0cb208cc13744f19caa26fc2f385ed0bde13c44784e398316162c75944f180be4a3470e84f11c7135ae9138d6a937f39542f385ed0bde23c423f805f09e20fec5758651137d3a5622785ca9cef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3292412c241104a1dd2234c78708d128b621684c287c710bc1f1475f8ebe287a41ac3a1106927ee0c3905293670e9c1d08a2c8c4f189c1d389fa8a2714342898e7c8b730fe428145258a4a41ca2d9cddf18fe062481845af9366374205dc0bb0b6616bc59c40bb967e16e45ac40b98172519405d4451916a11f4228910f010243c263ecee31d62060c61e4c4f9d623b8c0bf8d92982b30546ee8f3f02f631f260acc4f02fe060c60a46cd8d9a525a670c6ff0e0e2a2a1f1c3e30825326e0428410960b10145824c8399ca2daa631c69f1c151c0e6318c828d2f1c1c55544658d2e090464d8587088a029423246618dde140a2b2c2e50dfe16241d084c90e2a1c0c67086610ac92f0e14e8bc298bb0e842c88c5c9a0b4f544044cf3a09241142878e7899cb1d9c5b64ce1912e459444e84c90b124e9266dc77514551876353861c999f164c3498890998b2d54661c76716ad32fe5bd876716f929be1d383a114dd32ce26487150b5a10147f78b9910a221ac396888a99431a8c6504caf906224cc45d485b91c60ca2305c60b099646622b3c66b0acd19a638383a70e8e216c44b8669275d32a6383820499430fec650430986ba0c22650c70b25a1327e9aa8356816f101405b470385ca1c0c3354c9b8992314a649d0751926060c7ab4c958e5a1cbc80941f583ea21b2647cdf51d6131ce1958f5898bb0eec8d94c2582fe37ba56ccda102fa3b0a553c5ad168d28d651a900c84d72a9c56c8c5d02fa3092049d11d252202d4049826a98e30a5c14e8f9c936731c40c48ffe8403080415a421f9366087c7c0821b1fa131962c88b2098b72ed47694c5796de296c2c480548d833ad40d18e1085e71b041794875811621d210fc223043d19ce49f857a862b19cc18a828498a308c41a64c37846207aa618c08500fa130a5f6cbed1d752b4677f8ad119e901ee03d820c97f30e3c37e4b91991e3af2306c60d0e160fb22f1c5e317f11c065c8824926950b3e3f382ce838b07143804bdb97b63af2614ccf31dfa067c7104bf797ee036c06b8c3a97ef339c0708bf6984f066475f4c0398063b0260fc4ff086647ba60ec43715c529161e18a44946f28dc6834c0b9e02066467b4c039a2638940ce8e1895431a4c5504bf98bbe3aea5f6cefb032a387a5edcefd033233ca5eacbd519892f4e62e8bd318152bf66a98e8f03263d52500c107057117762ee90508fd71fac1d483a1140126865528df127e9263e4d083a1074e29c2318c6a50c61077e1b481df131120461b4941d13111fae408898e8ba71fac57e83c515590d563c383d281ef03dc2e9909106a929de37784fc932713443229406873f26d41cf89928747512450183a314e528e651c8bda81fb03f425d47b58f6a0e8453b4beb81ee4a425edd241017d28e61e280be944728e45114a3f8e1e4bd251bc1950332336a4faca3f146d267e1b6836b011120d61d489f48bcb0e7c41a43a5873e0e944cf45d98bb217922eed0470a2239fa125c24b006117662ed85dd0bb23d6a5ebc107283d26e64dc812c979b02bc5cf4bcb998634225e4cc651b8a05ec79546bb9c861aec1a64b2396463b0251cc3c114712ee6111821b042a3db25dacbb505260a5c6724bb599d60a547654b299796370c14a8cbc964749846cf4aeb81e2130a568c19f1c452a265448ebe954b2a940ca81931aa12a96746819919b92a2671181951dfd080e101834c94f31d7c4f645ab82de2aea2d2c5a50b562cfa524c027285d28e61e38a4094472c1c1de8a66855738a415548ada6fe22b475381931ae11bb6376867b0ea614fa4eacc9b19cd065e5248aa5032e345a10fc21f044a08641968f6e920b24145da49cf8e6e14fa4e3c10d15110bce179835082231be4088449fa40e127a02dc14b00b514a60a6852884ff087413f496f86d625ba4e2c71f25b51ece2da87b2937f044c4df49b3844233824cac15f1001238e11388e2816f1ad405b497f81d225fa185c707061524165e2819d1771230e79788c3199e065467e48bf878e0f0451b48ad832e066c66e48878336065c66a404b809601146b048358eb626523edc6e327f90cfe39d833e8f7f30a40c48d768f5b2fe40c48cb28f230ccc1988e508cef1eac2af464b8dda1bac73b90f08c5f400c568909c8baf33b45e3818901bd162e38592e888bb117484c8ca908b6420a195cda3065503662c880d888bf117c4e289c70b72273a22fc9d513ba16b44e640d98c96036222ec45d192a1164650445d88ba117c83e453b8ce219e415b44f589ea36742c58d8c89eb13d471c817d1d7d13d627a8da70b1637a227ace391de5137e86790912261127e42b820f05da0c92234c063181d10d632284ba865730740c18dfa862f2f6c4438c3703123632137c26f18ae36b2137cc1f02f605fc64f423b806a46ea0e4ce2b03e505d601381c9111905a68679091196d041611893c481b34e045944009801203640ba8105047605a488e81b7251a2aea0b4c00901b205a411d84ef0cee233a11dc17501b213bc27981690012058c84a823b0aae0cac41a423b82c62002082d2a9020905d611d80d909de13cc0048169119e05d433b423b81b213cc277909508fe05a4004849f079a42c414d867f098205cc3df8f1d0d8a3c3a0dbc107151105a60b4800904de08ec0db928d062e036211dc1b701b24a9c27784f509e6) (ReplayFast.packedGroup 6 0x3a44708f99006a2ca254fd15f255e0ed48af87f31b7647ba454c8a91df9238e3988155089522a676f8efb0cc31cc4454453788da36521dfc3bf074e2a7a195cc73065636ac0c48c5489c710dc27f44798a42138a213c427084a2f9221fc07f01064d9205cc645017101de0838962803705cc03b8661079e0f2411a801b10fe14dc29f401b80ee198411a83c9079e03d429f8537087e43c4013854710d2006a21fc0770cc20f241e782350a7e14dc07a82d504f24dd400dc17309ea16740ff847908ea194455d801b0b96148c296843e8a6f4dbc8ac81610056042429b83728cc3238c03b80f9114a481429f8e4317060f34330817303ae3ba46cb818718812e0e03b88e301f2481429f928d170643c484882df004e0162613c101057d2e0e471807701f22294902853f1c860f3416a90e912cf233c6d648e38a7e19840b988e3161a323c1e98077076a075c16a86bb0b96391c2918bdb0e6223da471c3d301f601da330c0770cc2199e07c871c8cc30f4c1da807726de05cc144c2d5051111ee0b982899c8e2aea07dc27b076902c67788ebd0302311203bc17300ee02c423d80fb07962c3429f86610b961ca491387530d0219c40b98771062e0ed42ce8289099e238c62f8b831aee0a4c3638fbe8cc301dc23d8173016203ec1e581d71619192e9568c3106e5184670a93c4890f034455d41d7919e02fc1dc921281f711ec058807702e621fca1a80fb2876172c394853f0ea6030c60b8ed5025a0e8c77b872d1de22f7c0eb447b81624dbc8ac802b021211eca1d85370a7d11ee058936f22b200ac084847b0a7e14dc99883cb004a05cc24383b48a6f0dac2e5872906af235c1ab44c5a662121e16180cb157511ee058816107aa48141b985cb0e524564015816106e604249b7835711ae14fa235c9d50d962b921a2c72d1dcd09de2e58725099e14dc8e3421f825a3694398872f20e1075e0b98da6816302c41da83d082b71cc47734137810a25c2058c07702e604dc2ce8ac50162056c18b87331dae03ec78786cb025a1cbc0618f1c82b702c409b8ac50b3a05cc9b783d701da2b42058c077026e2b142ce817301620c5c399920522be02b42628659056504de29f807707ae48148af8659026e1fcc959815a826f457c90290fd0fe604da0e6c6e30cc104de09b815ba4121d4a09bc6a70d021d3c2438289282a13dc273929d0c2102c638e83d680ef01dc1da8db480ef05cc6da8077079602c42ce8ac5277e039677f8c2719e902c66da8077079609dc13e8d570a7e1cdc0b980b1015e039402f928d0caa2aec20e928302e64a3455d92d3009e1d3ca0a815b026e14b41a281cd1799056e0b992071576056c291837304724ab476a85d918ad039629f83cb1aae15fc23c847508d6259c0ff81170d7e14fc3a7941502e6355c328937501ca0dac55d85230a5a10fc00d41178c961d4a072d20701ca05cc76a812d0e9e50542848abb02b6148c296837302a22f6c02482110da61cb40a5912680ef36d413b827d1aae14fc0b983d7240a03cc33380ad114a06f49468d6b1c86083403b859d158a2b4203bc14300de05cc05781ff03ae4d0410f807722ce13fc0e683f1022d01de39b928d199a05cc2bf847908f6259c0a8874f282a142461489d515ca177c03b4db587a21bdc1ea42b3856633b40964d57932a461c4ca936f0a7e05cc6ab82771b6a456401593d926ea2aea308c7250c22239a6dac99507ad355e4ca83d49a2b355c3988d1498bf47c46cc8650912b3f5c14287010196317c44a4daf827604fc015810f26092236124888c822f244c01893150dd2045a6d6d20d153602fa61ecc3d1db9238647090349b4f167456288351de536965a480bf077229ca6d1c5891de52b66731904f0d8e3f6234dcad90d35198e2678663002214d20a9c5411661052e6d1814b02a638226d1cf65029e36d239ac541025a1cd45cb4da18e5a35da419d3150b390b3e36582cf1065366e7e8872d1f99355e6ed872d1bc134f66ab8edc981b1cb469e4a9b981a2a6c73a83351f5936661fd870b0a05364661881289b1f163c2c48b6e86130c245184c3998723af257dc20d041e020c57d4d779bda3b0a6b8cf630e5a3da26b0c5510a6934563978e08987b30f40c38d92981b2a6c19983311c911e4668a87911cdd2fce0c1817f17e506360c68c0c9ab335f46e083371bad355e6c9817d1d612b661498ad898df05540a68de6989b011414b903497072e0c7564a2d8dc61b9c29a47339dc630f40c48d92884739346268c6f1d65106621284192111039e21180e6830b1ccc0c2817f1afd1ccea288e7e884712242468d60884303c451640618e6601820a8c1510842425c211907a9873366c0bd8c449707363c0bd8c3894bf297c7774151884a355a02dc05b1706054241ac3a71069054679e814d02a236ba6abc41f084e4202210c421085241fa69ec22300c13466038806f06e52ea65d48db705fe375a56cc2971a3105d60e1817494bf3aec0be8d9894772b6477b43099476297c4f982e3061134b627b84869a3f3ebc81f829d1a89345e212912694f7023c60744a9895229ea683c4d10a012e3e82985111d011a6e9958d2689531744254920a84e703d4139847a8c2b3d5c30a8f4f1e5218cc5c7426d83aa1a6c1364ce5880a2e7250ac0a51429316662c81891b5d31fe7028f6302f6)) (q (ReplayFast.packedGroup 6 0x836058936f00b2006c29f8abb24e60862058c20d240a016400d80b122760e3c8f990cf0dae0f420edcc17050a308c0ed81ee81630834902915f00b2006c1e6853f0cb202c40d387f31da902c602c801b24da49cc8af80b10d0219fc3f9913126024acc71782f907ba478c56840b1a2be02c43a9420d80b2006c106831682a3473c55d407b993e0d4202cc6ed0036016403d856b02a208d4902915f28d64a1c8df8b190506087c07c891f037a0a24597881f0b990a2612682c725121be46cc4283a40a05941b9835b227a172c46384f712a908d6144931c843f01641e841518036016403d856b02a24a1c58c821f046a0a0a144ca1905f2455211ac23502960dcc29f91fd165e2acc12690fd25110a0e02c83d2843f4a1c89e82f1251e043408b853e82a301641ea407b80b2006c03d946b240a054407c80ad0a7e47f416f9167058d054600d920507a214fc0b2929706e501ee02c8355181d016600d838500b2457c03d856b16321fcc10f407b80b21eac02c83cb079a48148af946b00360e141d783950a7e207c32c815105060a2495a84ff0ea60f9c95987bd158a4b5c68388490e160d4403d88cf017e34c42ed84a9143a2e045a486c885130acc7e7902b005e40ca141d15f0fe50546902915f00360e1439d93a7255e148488a83510b8e233c03d870b025a363c02a830881631c9437186ef255e140202cc1510eb202c40838a190f0e4a1c00d8387075e020c1eb8059165d09be4788be90946319c0bd8c04843f14fc2e58725099e239c696875282a3054400d820d919e069a0a8c01b01624a1c1c383af02a209bc10683c9182a19848928c1900fa028c0cc93a718b23d8a106c53f18320f5c60993d926aa1b2c0968d8f17920a4c3b48a5a82a314fc60c81bf00fa028c0cc93a7021a02e43928753255a12ec5f388cf216a04b46c78d70816315ac0a8936f0eb21e1c98f808507ae30c489285d9001e0f5c72780b1146e0834330872d0c6a3d02106ca3709461cc469c4151803605ac2b583af0a7e171c05c80a3224a448c85083d7244e50ea05cc639116604ec1eb9227165d02c664a8c92814701f460c8199033e1efc4d0407d97962fcc3d640499dd20e8c759402f8d8e220200dc0a3043e01f400d815101720124333842309de046441a86450162108c2bf84bb041a3bbc33084a9005e2a84172830a84f70574398900e843f01f4051878728d60f4a0aec72f0e5a40220a8c04905ba054416a815c841b178c058415d81461c749b7848682a3028c02482dd0e3a0d5403ec3b500fa012405183cd26de0a2203ec0490146477498f875900fa020c042833d079a0f249b784c30bb2003c29f8e430cb203fe0eb8c951aaa2f3c7ab40a38092028c90280f901fe4a340a890f121220b7c013805980b214fa0a8c0a3009203e445283cd079e481416a853f1c8608344b340ff8092028c1e783cd01fe03e4056915f0fe6087c23a40ff8146012407c88a5079a0f3c9028a490a7e390c08089668147006c05180ff02a219140ae421f8da6263a0aec4f5043e297c946802f09520e646748eb303323ba20a8c01b014603fc4b1810d022629242b5853f022e075c369898f0989045e1ab86ba81ff21fc2b58c0e8147012400d83b5079209ec16a82db0146323c586853f1c8e075c2e38727157636bc0ae8c31187219846d940a38ad6292460c853f03ae171c39388d70d76141c9d39166809303fc08b86f700921e1c00d864526de45640158161087e0dcc08483570a7d012608b8049003614fc2e3930d01fe4a340518aba8297021404383728093461c29f80ff00364a3412e87270b8e045c1b6836b01460f543a9827d050619fc33d857b0ad2087c308864b1daa04b439387530cf61ce455d8bdb25a60d2c09d872d09ee00b40a89281082601240a5831d1e25192e39c84ed279a2aea308c6510e16223a2bdc57b27262aea0a5cfeb1eae052c5dc93668327064c67444c59bc640fc0bf8f4288f3017c23c82bc814703fc4b1810d0226023c524801b0ad615cc08b83590a7e171c94683572876184432585490146176432a88b5131e10d63ee81d7134230948e143a3832a385a07fc1170a7e03fc9b7915902c200ac08483a3240a0d5c1b943a38a7e045c07f878722b20424012802b26de0f541da8357287613121abc36b0e4e0d5a07fc01b0a7e045c07f8435240a457ca1a83cb0fe650ec39386590ea63b5460b83a31dd20c7477744358ee22c3421a8db30d960c76322802f03ae0ef49138fbe81ff006c29f85c7022e15ac52480ff240a457ca1a92af020250ec393870c81ff045c00d856b0ae214fc2e38c190fb2075c524836b06da1c9c91388d711264284283816f01fe1ba4505831c8fb329243258c310fb24ab439388d70e1b459c28343bf8f6a0efc4d94117803614fc1eb915f0fe6171c9579205022e2a7c35f874f1706390c3864b8382b236ba54fd15f0fe64abc3a987270e192386396873120311c360eb88a88c1b1cc476f4475987a3bc43308eee843f11d425d421981a65194068411787a2006c29f85c727360f5c8af840b0f562124957946b240a29242b8856b0ae61ce46b58d23041e1fcc32c8a9f01e6023c2f089631002508c08b825d02861d3c10c8ced0c1a1c3410f8ff91ffa19847e8421f83ae479210cc21917ba04b405f8d31084e238410f8d9a91c3) (ReplayFast.packedGroup 6 0x1bd409d841d0df2489c9a081e71765128e2cf857f09461d9c23a8b3316da2c241d082bd08e628ac1d9923489471d9c5998b6d09921b342378aaa83ef07dc8c040498c06167c2ca857f009212a40b992a70afe11f41c2c7670d261e641c28ae916222ad41d083b915210e163b384450ac6214442a882d1096128c916838515e5128e2228693157e2abc35784a12902128c24b4385826248b41c28e1e8953167c243c46f08fb1a4c3b3847d162e2cb45888b930e3e1124582885088fb11142b187670d2621443be88a1292e2a1c5518a8b08f31c7c582446fa1160eb405881b480934a9c2cf846f02e61d9c5998b6d16120e8415e847314560ecc02444758ece2b849198b0888df167c2378815053e189c239c7670b2632a4599446f89d2017c3b38b3316da13243668aab0e5622ea232d227017d11465ea937c8557017c07782aa887f025496e44359b4230e2213ca69077a2c221f6c749117d0f7633f9250876340ec2468d3e87473b541d18a3b1c6a35da1d1c6c51daa297c71a8db2873b2ccc2508b568733300c3608d131c310e4e584922115c10e1e5998cdb16ad0e1657784a115d10d5e4dc85410cbd06760ce86c086ab0d541ab819d034a338a1abcc0b1d810d561aa8eb5033633aa1aacc0b1ea90c761d88caa86274efc0cb82c9827e4dac0a042bd873a119213bc673072509ce076827684e3021c13941118dde04420efc3b303bd071613881c483db07b4888428984560b22141c3cd176109de02889d684e701c44bb421f8b5a1552106c71f259d075e2d68b9881ff0ebc51340f7883e45c422c84b481eb233c8ff40d58b2a02c2062c98928020d32058c173251e21c203ac3691311018e1ea80438dda273c00d80430796018c03a870f0a7e1c9406280b1062648da062c15928a902c6417801b075a171c0b987250ea61c3c13b80ad119e2f7c16e8d8f0b3a3bfa03ac729147e14ac88d406380860f3400d853f00c603b490288a50f3238bca0586bf1add018e021853f07960f3400d83ad240a35ac031807517061c9c7424075a40a35ac17e915f00361e6432c87f31daa0b744544063808614fc1e692051ad60bf48af83cb00360eb438791dd109229249cd87990412104c031831f0fea1c7406a86591822075c3698235001e34c464a84271f1a3a4483888af20c9018e0b982fd1a0d0166297852b1175010e4e7801b0e1e01d4189804309d21bec27780f500b20c6406283ad132214fc40688e70e9e3a54346847301fd010e00d807506320f5c02c8063132214fc3cc828918fa08d455d8043016103d64e78059003601d418c83ad01ea006c4c880f709de14fc3cc84bb01ff075c5c88bed0cc23b7a07bc99101ee2b1454440f793224f4422a89ff157503d600d828300e9016603a801b075a0cf418f831306320314031870f00ee4774524817311f615c44c886fb0a7e01642e3880d0e9e0f5c07a8e6b01ee03fc2378aca81eb0f5c47d8991149212ec35480f501ee03fe07f85d9001d03de11b80c30f824a8a07ac4f324861512059c3c3077a2ab203ac063043e21a400d83ad0a7e1cdc03a91dd01ee38d407a80b304e6009435f82df165e2fbc174820c81ef006c1d6807523ba087c031853f0e6e21a418e40758a7e1cdc031821f10d20af41e4946f0166313c0128abb272a2f6c330807501ee4ae435f8ad2857b14fc39b821f00c621a41aa853f043e018c43480c500360eb41ca870f0a924ce44b189bf273605cc040810d00b2171c3cc933b057a102c64685d906b210d21aac01b063b1c3c185c3d7083a2aea159c2d7184d087e00d83ad0566477410f42dda42e02fa10fc53f161a087c0eb836905d2216c5d942b398320c5c00d83ad02e615c429f880d03ad08d647b88cf21e5031634086890cf2006c06287d50506031434486790d021f5400d870f046a10741eb423580c6031411a828990d22aea11ac063018a424434086890cf24fbc07b868b00360eb438791dd137e05cc23e84791a0d031634586810d1219e400d83ad018a264411a828917b22aea144c01b018a0a0e18c83d6846b1a04344867917ad031600d83ad0a7e03148ee8681043f2c343a9872703ad0316340867900361c3c18b8dc70e4e075c60c40638766006a02cc73700c605cc1f6874f00b1018e39b8173283e15c42f640598e7243fa00dc23500c6006c02c80c5075e1c6c946821f01e60f34452846b034d087e00d80590a7e0ebc031926d018a1c6c10f83d702962acc76a81a6843f006c02c853f075e018c9369273251a087c05940c5818a08d6031801b24d614fa062c01b0a7e0ebc0318059251a49cc93680c501660f3410fcb2f004a083609c8aba818b006c02c83af0a7e018c936928d018a265407980ad22ce137a062c3d7287643c401291691575018e00d805900c6178410680c505f20b1a106c01b00b2018c2f083af1002059ca35916723ad018e0318059011e006c646943b1a324a442a483af058e4ca40898031113605c2031c059011e006c946881505e24b24031854926723234040807f0a7e35ac92a8727156619c433f889302e203143d184510a0e0af499785d9001e24344668b8524ca2d1c5b0936d080a3e3a058c0b106660cc470940b19c320cd4765405981624dbc02c801b041a199c0af871d02520d6c07682f915ca2754898868b0d96069c9e88d8f15a1))) (q (q (ReplayFast.packedGroup 6 0x48d423987988133473c04c80d28b9b101430484c90892220c93b92fd10522f0c86a45bf83f64ef48b093c68b7b22e4342858a8b6f170c2af89570b2a280468345ad852a3eb2062c3690189164e42b89a68af716c452944ed8a821e9a127c3a11b45092e127824a833736346cf819b19611386288850f2041103e03f840e88c716d42db8b5683f30c240fc92a9070b179c0f3434b8a92137a0fcc1e70bce0c242bf85590b2a166c27684e10aae0d2c0b9829f06ae15040fc889722ca121c1c28cbe86970d540ce813b004a118c07783d7120a0d2a231c99f15be032a184c46303ce179c2bf859509da13ac2ab85592432164c18485410af50c2690c84f1113200243dd90b125e212c405f812d21424f2c338820f21960c2432881f1078618544438afc8af714f42bd81170ece2db43bb8ae08af715ec05f4593a4520b640ce83d706e650ec115902c88c7079c2f3859502e648640ce40bb8176118a2bdcb6b0eee2dea2b8ca4513e90e66374834e833b300c0ce839883af10140eb4487967a121c2db8b3c8ad30ce4986911087830f04a3a45658e2e496a233c467166102e639180b88133026415e4513957e2d440fd8a4c87fb33cc2898b8e83cf165401e81e70b3617a488590f928b202a495483fd02e615921fed0b10ce21d5437786e328b222643dd84f125e212c43ac85030866258497283fc8acb04fc0cb40b78e3e02da243c5bf090d158e2a08cbe83cf15040f38595197d15563048243114d14861d683d483cf079c1ab405f9e2e1cc4772405980be0162257c05f095d13de02f8cae89d3017ca0f433f80be0cfa273c05f279912ee02f8bd0823b017c08e447d80be4fba12ac05f04a911d602f8b5288e7017c4c8430780be0c1a1a5c05f069511be02f896c80af017c02b444580be467a21bc05f22d510d602f88ba8623017c188441d80be48da1d1c05f25c10c8602f8320870f017c864436180be4482185c05f22290af602f868c83cf166c2a0855d057a133c0f38173007a17a42bf830b0e5214c421684bf01e20d5218ec3a11ecd0c2e18583610b6a330a15ec03d0bd215740f38173167a15fc1c2877d11420c740fc836905790c760f3857f06390d86583812d166202fc1d086ff0d3a3d9a15ecf171dca0e1c3988b0916da2ccc1d082bd1dea0ecc515431d861616c4641430b8aba11d41c341e7807a15042bf81e70afe07e444b9165064e0c720f3c49d24520c2c0f38b3086170c2c2da831d83ce2d52185c4450ac6214441681e716aa1dcc53342c9913e0f9ca2041f9999e2cc4a4b8aa8807b166c01e40b98c121b844694079818e090c0fc404989760a9a01ec0b9009202e401e86030b2a01e4096846f13b101e62cf807885671d9c4e940798ece01e44ed41a78ece272a05ec6930d3a270205cc357007b02f401e80498b8a180a01ec603017a012405c805f23ba13dc27384f90b2a1cdc01e880d00be167c1f3857f063a04b40d393bf15760c2c5ed841d1c6a1cc469e41a798720acc39884371566323a01ed1dd09f2069c159843700790ace1d184350259069e9df82c8817302f42ca92f10172069a137c2b306c1069e0d3804882a3054489841a78b3e13e42ca83e70afe09bc0d3831d8ece11f45a08b1d151e195c3bd949684df0bac18e83ad2452472423988b3214232ac59281a70d8a09ba24bc3a107522812239ca2121690c2e02f830a863b0eb418e887e88c72dec2d88b6a817b180c23180490b2a13e42a0859f017a04b45bd8b31160e1bfc24b40bda3ba15fc1d191d109d2167c3b38117161202f41d0877d08e61dbc45b8a2a89d3167c23ac475022d13161dc901e88c7118c02444bd875a2302231c5950c06069c08b81a709f215fc3ae80bd10a21df43bc88a108c6119e3b38b3288c71a4c44883e7088a118c23380a10b260eb425e91d10d8a2c9225dc1fb041b1b7c10644b59a6a346c19a8cd4874b0e944c3839b130912a6a38889e89470f041e38a42890f16f459a427b91c23254838415d82ba09ec82a42c985922aea232d15902120e32024c049025a165423289d906ae180c237c57f0b8a27244e88cb313cd1196024812d0dfe16542378b1b0d3a15045bd86030afe069c57a83a10e8e225c869895d245a119452b446f809211bc09686030afe167c2e281a70dfe121c58a8af1092f0e841024487870a1df445086ff090e1d1c3149253140e2c9c57387c70aca29f2243c3a115da32cc580446f8092180c2cf81a7070f04b437f81530a8208141d08b06809301242ca83870ece276a1c3c3570c06167c2e2876700f3270c4e589d3214e21444168079080a27a21c2cb93064e158c2228b0a817b167c1938563088a2c4a05cc81505e202e493640498c06165402480bd0b8a045e3b3875d16f902f630185950afe02f205cc117021a02e205ec6930b3e1d9c3ae8b1d16b62df45a086af088612841c2817315ee0e847778bbb070e286c1d98a8f292e1c1c44f8dc9105a296424b86bf05aa02f4928438788861abc3498824870b110c3b3869308de2ddc547871f292e2c1444f40498eba017c301859f0b2a15fc02484cf0b8a079c0b9876708ea2c241ce872907422ef451f847283cf1d9c1ce8b57064e21443bc882d070e1dcc8ce8a688093180c2cf85950afe0124251848702e60e8c301859f08fa017c30187370b3e1c3c84583850a06) (ReplayFast.packedGroup 6 0xc49f407180061992037c003126501b6001892e80c7000c8bb405380060b62028c0031241013e001891e809b000c48c40318006245a011c00311e5008600188ee803f000c226401d8006244a003c00300610016044800380da01cc01084c3003a0014003806f0ada01b401081bd000601c400f82df00c5007e00e8005086e001c037806d004206f4026804f0e1a2aec16391bf003e0b8409189a10c66176c49d892b129e0a9c480401f800615ac8df401d80de01b401081bd009a013c00f801d0b55008600280030b86008400e801f02e21732010c0030042008c2e185c1128a1d744a04023800a007400f81710042000c2f8806d00de21bc49389390046001c029926a804701b4001806f10de17c40d789150f66236c9138177077223fa010c0030be217bc00f801d009a013c03880730a12008401181710b9e014432c828d01fe3b541e78ae518521b140ad40ff800617bc0bc893080a7013402783cd0e0211ac47240518a12000c01185cf003a15b400f8171004217ac2f7806d00de0134027926b185206d486783cb025243c439987310519008e01180028043000c2f580210047170c0024021803e0074026804f0bfd000e201807300da12fc010802307de246c00e856d016a000c028801f009a013c3a480531c4a337c7298c3502de0a7405288d911961d4407f40538006014c026819f10390fbe0018053009a013c1f784610a22358c0cf874880470084039806d080612fc029804f000614cc026891d124e250423084a11ad2067c834402180a6013c0018533004225043b38942804316ec0118021003a007c39584a48807014c02780030a66447420184510b6216ec4944451924e16d449c4403809e013400e801f223a05c40cbce2519ee067c7804005930615044bd4003800a4474037806d003e0074026804f02e2065c0d781bd0806014c00e806d00de013c026801f02e2065c0de85f90bd2000c7868f1119ee15042458936800b15b4037806d003e007405a875f000a06f42fc85f508a205c424a85e900061f44279845c892b007400f845102e20014037806d037a06bc201d10b09e2197c2a7800908051146002806f00da06f4255800500de01b40de85f90bea1d7c2a0874e800b007c00e804f009a065c0b78375237e01b40298073097e001421b812300122504498837b0ae2242a002c07300da12fc24a875f003a02d422884ef09e617a43a7800508b9114600f801d009e01340cb816f06ea46fc03680b508a2260c1bd4495809e01340cb91bf00de01cc2ad812309291d7e49287671245100e4a088e5080624c23a7c04d00a615b449b859101cd11462b6804d009e2f4c228817b1a151c06028804d009e1c023a4c053009e1cfe8318e8f0a2241ba11fc23f0cdd192e3048b0510f1190e3a28cd28c672374472876d11d105e64b48053003e00742e285c31282252c0bc840514d61cb47844403818e014c026895e82ef02a400f801d0042008c027807100e619640bb84a511b224b44938935244e190c20188fc82ef01c4039865900de01b4029804d009e192c3a486331d0e35340d08ef920d2170c0bb46338c661cfa3a4c0a9003e007402788df127a489c88589030b8604c40bc8e188e7f3554245906a8e37417c3629064886f1c9c38d4007800e1d4421b472b8ece24d2325c05300a20134325471b85e24702325cd1b1f66122c7da45e98a9e17a22ffc17115a11736026804f157515b62b688bc89af4ad48f584ff0a621c2c0ec42f78bf617fca35868c8227044c17b816e81cf039c26b458d8d46432a1c1c2430b99033e47b858d151e033c53a91390b86442c9548a3314da2a8c12183bd0d6e07ec54380c70705163647b91390b1a02a4545458d9a4a16345c9885115462a1c096871f08921a4c582405d89920b9c1dc864b0e7e01722c6c5b5150d033e2c68a33134a033c00d800f0e364aa43dd91c514da27e4551812d150e2a2c1e1840511a91c6e3af800e8b1b2694067800f003624443af40cf934a033c89c80a9150e2a2c55184050b1a1c6c519910b24e6489c21b83850eae29b445981311d3116362c4858d151d1c6e54380c7052202a45458aa3080a16ec35a877f151e170c95484f1025a29b4459813128e51636268858d1f92164453f458d801e006c2c6911d14fd1c366338d5d19b115c6098846082730204042808702710fb63b58a7884ab0fb42b8409981320954066419b832e11cc0cd46fb9d823bd40be81811b3e312423986fa8e032ed44ea46fba51a065a376c10d23c51b863718a768d9b10940aa87848d932b744ee85b513991b061428c1718461c0235dc43b15c51a362678c1e823b0474a354689837a165c0b881730226475a342c239120d19ee09a87291ac112362468d3b204e122c810448d891a34dc2448d38891b12345fd44e189c239b2230c46119bd19ce0dd81b90111198e52783c31581197e4a3892d11be1ecc580403d807a181232ace7b1c0639fa09cc1390cc50e9641a83a4854329341508a548c971c8c651463583ce17fa30ac7671481180e46792128b2708a42c943858bd60e122f6c6ff0b220df22f4c04f23950e8e1d181408bcf4aac69f45cd8e3e17322f1cc8d00f917662ec8b1485d31e64393925528360ba41b492a710b517663b38b168ad30e8440182410ede0e043be93ce821f0504087856881a7)) (q (ReplayFast.packedGroup 6 0x1ba404642d385aa0f34169422785aa0f3411382d3874a47f4168c357056f47ec3ae8626844f06e40298557044d0a0e0968149019d089e1e682d505ae06e407c83cf02ba04b4067828328d605240ad82d0829351ac113932902910a0e1e783cd02ba04b40dc80f905060adc1688eef0d8a3bda168c9610bee13fa15bc12d26de04a40128ef70d8a3bbc2f885f713fe4eec00b8ad085070b540dc8053096e166c1fa847f09fe4d8c9f34227a8d629240a4c5471a3a1b141f5413388fe2e1c14140e387420ea450140c58b360fec89786a3264a056a050cfc105a1025e94680a105a603140a480ed02be1c740998bc108e63bfc07182270052009404b8129097e38bc15b86bf14720fa478785f10bf22d0c78d8533090d0fa63658ed6844f502c169417d8d9628e20a4c0a105a6031476680ed0e3a2f042398e23188e0f3c0be8227028e05241afc0252815052610b83cd1de617440af812905f60d7c3fc90ef0c1e3b1c11784a5082a155c78a873124c50316076815f178211cc0a483cd055a032c0138025174e0314094414981da1c745e084731c46311c0a48f150bde3c6c0d18efe829300cc5e084731c4603b40af871d1dae03842108f0f0ba2011c0a4842515c630742188f051e16116c1ed83e8884b3c3c76b8f1d12fe0a4471744218ba2011c2f885f90d763c6c78a8f1d0292143c60642d381422f042398a8880cf1cc48b7806684ff3ee4113c7911d1a0cd480a41fd8e4e02fa0c0c43d15c505f61e78ee2826703b438e8e290561038e076815f036a04a401282f924ce032a050c0e31b3a311c0c38ef300c20c5c07683cd07963b5c3998eff014204cc78e843d09c504ce18b80ed188e367403080e3030e3bcc1e68ed707961ccc77f80a1010e04cc711814d01c21b1c397844b05220a4c1398ecc8143053411080e1000a05f4763827f04c21fdc3fe87c90fca07f41698ecd0d8e02820bec22704663b3478e82930d8e1cbc22541339dfe011c09981a30fa104ce6ce8317188e061c77983cb0e6605341e68ed701c204cc03080330aa217bc78784c71e2904ce0718719062d038e6ce8c47030e3bcc0308317028605640b28e230e66011c08180e302661ea40c083cd02fa3b5a0c0c181062e059c78a842508363c3c2108f0a830306e418b40e3862e059c78a81591c460214284851116d23c2a050cae31e3901860308cf501ae0602030c1190142061c779831701da0f2c03087331dfe06f419981591c45018608c80a1065e0c5c0718f150b8e061c77983cd07963b5c3998eff01c21cc419983c500c2388c74280a91301038e2e881190142061c7798317006a17e42f78f0f0fa20f341e580e31dae1ccc77f86cb029a08840d18e231d0a149c3c48f0a83030cbc08c80a1062e33d40c086411e2a17bc3e881a51dfd190608c80a1065e060467a8045062e171c030c14f0ba2046405081871de60c5c01a83cd079606ec0dc8ed70e663bfc110873100c20cc49ed8f1d1d9a3074782418199ea0c5c902915f1dfe2b440d28e85129a3c6c0c085231e1e177c78a45c78a120cbc0988e851c45131e11086cd0e62131a10ac215270515462f8915f15d506de0798093036d14d62fb835a89d7007c9f044d7869243aa262c3fb0e161632237c22f009d0fc63988016862b133c26b4063846e018a183cdf71b02068465e42eda08239d40d08d3e85c3405c0d08d34855f3c040c5cceb034238620c0c09f0c66006c0219247246a174a0bec221132d02ce7798c47030e367204fc6330e6e1c941708291099e4fe415791c50036010c1838435083a0bb417780b31dd21fac0c08d970316061c0be8eff18823ad49ba86f7013d06067748473062a3ad455d818126ea310218ac667132a0c52157c725099e05cc21a801b238907b6239846f0a69027e267870f240a457c157859d03da15446ad84eb06b6100c463809e83db1c3c2818d9907e207b2157c2af10661402170c6410b8e167c46787250e6e18cc00d84cf083a0c1c21a82e116de2b3c2628af88c83444c4678a5a8c67233c4ef461da4520eb43e992350c2b0fdc25f41a786ae069c30a861d0ece233c2e185c5070a276c00489d328f621443bc882d1e5a1dcc1f3899b0dc22a7230ec8cf034e1abc954910b133602a43b389e9135a274c0fd820d854e04c42dd84050419008658180210abd185625081a685ff35f417f8d7885670acc4e843ff877a11242da83ff0db61b3c36a86dd27410bde2ca85c110e6137417b45ff8bee079a2f4ca1f152d176e2d8931887470e8c2e6d21906724ad22d5c3f3069d050665389fb1c0d00b69539219028204fc37a850109fe00b404291ec8ae31854521456d9dfe45ec75a456ba05e3f0c19a8ea489f72a6406744f78dd21b8c1a844c3844e3142260c1f90c0912fe1b4941b069a1ca495344ab81520ba215fd22905aa010494686c0813b1ce426e93bb09821344541809d00050aae322816d1136000a089c2ab057d000e0018112894b000c339430980060c22125c003049512560018ade83f3000c0fc43e180060f82230c00309ed09de001827688a3000c5e6444d8006267a09ec003027907b600181ec886f000c4b5440380062e7a1f7c00311610b66001861c855f000c976428d800619020bcc003104505de001895a82b7000c4a8412380060aba07fc00309f50226001894880e7) (ReplayFast.packedGroup 6 0x47c99486fd031a0a0c47c85f90bde153c0108e8505a22a6c27680bf07d6347c17b81490d050a0e1e683cf01b2013c07182db045e08a411b811f031a0a0c8b3838d0dda0d5c15b815d153613b40678ae1078e0f6a141c3cf079a036402780e305b608bc1148237023e0e142fb828306ae189c8fd82f789da1d841e383db019d0a0e0ae828307d60bb61c682f923c5063614d91f9106d047e1d2811f01523a1454d80bf001205740678a3d155e0ef41ed411f84aa0bda071c04f01b20f341e783c105da0fc41f9818d023e038c16d8237106a0c1c17bc3db200a410c139c72f019d047e37386f30df21bbc267847506a1038e252855707e203640dc83cf01c6047c1c28a0b256a36bc27b411f87e60f3417683c1009e03640dc83cf023a05cc52488490b2a0e7c27b809c81c7047c252855707e60fc41e682ed0782013c06c83cf05ee140c27f84f7070a16540b9827301c50bde252855707e60f3417683c1009e03641fa82f702e60476183811c823f12942ab83f1037203e41e7834d07320d3c5f0840914160e1408f87290a61047e1e0859502e60e141e682ed009e036407c931316f2047a204c4cf02210d3e28191c7022106361f8804f01b20f3c117818d094a155c1fb8399069e1be42dc929c87e70bb41ab43f1809e03640dc83cf26de04a44b784d906990f6e5d48a9485db03640dc83cf0e6e02a439382ed045225bc1cc847485db1c9c17643998dc60e62183c30709d90f0606c81b9079a0f3c9e082f1071a1b5ca0485ab12dd0e7e1f992e6873b128c21343258a6e3bca183ca23078e1d9c21342ed815236bc72142af81660e1495480e2831b013c06c81b9079a03e41e787290e4e0fdc1a683f3262644ec0158b790a8e09e408f838506ae02ce059846d031a14da08fc35701c7038c08ecee9022715043da40e3877e3bd40d28ce880eb0bb41838187192230040d08c2c80db077c15740518672210c8f1404f8e1e03641e683cf0226047c0928075067201b402783850bde17c4565887b170e1b84058838d03be173c643875315a23b7c614880507e1013e03a806d079e0f34089811f06721c3c0dc80f901c6155c47c804f09ca0144237897325820bac4d8809d0eaa047409983ea81c701d403683cf079a044c08f8339024a1c3c06c80e315962e1c37085fb016225cc1c68755094a077c216832481c701d403683cf079a044c08f8339024a03642ca80b1036a077c07143258a66117c39f82b283bf266c4cc83c3135101d61e783cd0226047c06c861500e901b61e783cd0226047c092806d0b2a02c40da85f7070a0ce406c80f903be1bc44b982df0f8e391c32882ee839304b40e480be85df0abc57282dd0d8a3c7c67c81a11c4d077e1e783cd0226047c092806d0b2a02c40da8385067203643aa825501c738bc157406d81c60f3c1e68113023e0ce406c8593024a1c3c565887b170e13f437080b1064a25cc03684a515a64a7c13c801d03be095471785cf055d077e64387530cfe10220e2c2551dd1038e1e783cd0226047c19c8125037203e42ab88f9009e17bc028897305d60ae407183ea823f1c3c88886f901d617d42814113879a0bec06c81b90ba203e41e78063022601448e484150aae047c85d911106461bc4177916704f2478c1c285950eaa05cc1ab8c3d07d609546258efd0e5e0894931411f81f206e403183cf022601442ab843308560fd48e482db079a036427c85fb03be164c19c81c506ae047c2e18e4702e61d145684227933604b44f289b7135a27a44cc876283bf077c10484be838b0f3c06c83cd0b260ce40bbc227038a05da113c1c90ece02fa0e4cd3103921b1416e8c94839315ac47087311f560cdc73941c5825a071469886c50e8a31a20e2c3a1155d05de54d815d15b62ad42c88964822703e40dc8063079a0bec06c85d1079e044c2798177094a33441088973097e0bac19c81c501c62a6c0ae8a3d155e0ef481e9005208610a493141c5879a12944b982eb0de20bec4d784a5042206e407c8cd1079e0f342e88357023e02a464387550b860e7c20885f102e61c6c76f8c2908362384931417781b22b4a099c5e50f19047e54d815d1359044e1e683cf064631ac0e483f90949036608980d906ad044e0dc80530aae089c38782d505ae0f3407c83cf0e6e1afc54e910b09561bbc960838502ee13f487583f90d52071408940d98372014c2ab83cd044e4aec20a82d505ae174407c83cf01b20e142fb859b0b2a43440b980e3023e04cc0b98a291662029461f411f82e630fc7788eef1dba055436287310a9a3bdc4208063120e205c7758eed08b6047a099cee90e963bd206cc3cd044e4aec16a80d901c7125c3b380e281b306e40298557079a089c95d870f05f610542e880f9079e036480590511de61cc49318173044a2b2c031905881b30f340dc80530aae089c16a82d7079e0f6c328815d025a036425b83f50265036671592bb0e1e005c39c8783159611cc9ae881101b2410c82783c107390f6e2ab870f07f2422c565887b01624c4c2e783ea844f0f3416983db28d64dbc1138421870a0faa113c1b907b604a408580f9044e018c146840789fa1c2c32843db85a603e416b81b9044e0224031828d079a0f3c27f81b9120e0e141f48ef51dba3bbc7788eeb1dda31bc1ed840687d73bd477481a31c2d0fa62bc9155011b)))) (q (q (q (ReplayFast.packedGroup 6 0x3e42ba4227849a0b1c41890cf0eb2459a112c1f90c01084e87e83fb0d4644bc242843b2571081e268873911a21a8c2de41e98b3603d20efc9a30ece033a0e5cc1d07de0d4a0e4c4d7064245620e2c5f10035063676b86cb1e1d05de0bb80db051d05de69380e117fd058e7dd8fe9052a354a0aec3b50041052609584e081a71cdc069414591f613a209cc087027104ce2c4856882430e5c8ec411f82c612ba085c07f04e1040e267867a81f317cc2ff40e385ea00ac086807a804300841e840d99846225206bc0db1899018e2c4866880a30d24144402187a6002e01080f9114a0084005815d046a0f3c4b78e42801703e4010871d079a0144994832f0042042c02883cd079e0084031800b097a036406b8cb7065e01bc07c8a9b023e038c1ed822f157a0b5437e806d096a46dc06386d31689038e1e6832f00de0f3c54d811f1cce3e8c0818145079a4ca41ba802101f20f3c090879f0f421f1440780e30dfa04cc12e83ab00360b82099c5470bc23dec3078c7681c70f3401080e2823f0c04067872f0e62052419a8e8b051a3a4206bc32f00de4ca4126825307120aa42a383db1dbe033c54d872f02920cd406b8e9081b30f340288021058e455490286d680df1bb417640518042457c72780f9004206f40ac80ad00a20b5400583cd079e09ec06c911100de1bc424b8a9d026626da06cc32f079a0f3c06783a507b6047c54d405181b2002c19783cf00a243a47d181fb0da600844678b8482bb008429f405180420f341e78051065e03e487488a51535014606c800b00c60cbc01083cd079e05740c6859300a20c8c0bb8e4b03f62c020c6c30114e21dac539415d804203e4452832f21d203640ae80630602002c0c683350292033a0c6c3011c96035c1398e9081af085c180814d051a3a2c39883670ff243bc70c931d19aa035c71f82130c1e09742f08c2c81af08dc36b825d04f230b40c380d724d10576173800b00c60cbc01083cd079e164c028832302ee392c10b818d1d220a34745866102ba3a220c6c301029a06bc39783670ffa397470c880b263a1edc66a818d1d16059c2378801082a2784616418d801e17540d441778602053419a814902ee3ef411283670ff21e745c64177851a3edc3308d3102bb150c0f4910c82931cbc3988fbd051a3eda06cc02100d9002e010800b078601b64678fbe8017002c19783cd079e01b41dc80d91cca1bb4742838f02910366095819f15360ab4699406f879a0cbc1e7805100de2a6a036c32f00420f341e782d3222223043788a9d01b1002e0318021079a0f3c036800b0602057425e91fd078a17a20aec3cf079a01b4031800b060200840ae8a9d0de2444406783b914e21db4539415d865e008406cc5d314720ee406c400b80da0cbc1e6800b0dda3a141c783b90291002e1e6806d05aa018c0a68333065e0f3c54d800b055a01bc669811f1c7a087470b85e1185627843fe85290e5e1cc4741828d1cf901b61998063065e0f341e7815d060201b466388571535057601083cf02ba12f41e18a2f0ed628c20aec3b9078615c20a4c021105e174c51c80d98eda1d94584406380c601b601080f91149018e06c832f079e018c037811f079a01b40a48d7d05fe3614067828d0e5e362a0a4c32f079e018c0bb814881b30cbc1e7806300de047c0a483cd00da14f406c815d23223454067817705fd036606c80210bbe18ca0bbc333033e364c3728cb882bb37641998d8282930f341e78dd700de047c1ed80cf0e5e1cc46fc828d1be5047e42b82d5265d03661e783cd00da018c197806f00420f3406c932902172e94071d1fd0a7d036641a82d521d101be11483cf039501b66ea8de3066635fa031cd5900c6370c19a8d8080c70ccc1988d7a809f1e4413f4021809e06e41e680f9004212942ab806f28d64dbc094810b023e018c0368421080d01b601084a50aae013c037946b079a06e40948109071a03e408f89070112018c06c80250196042c9b780e32422194438584fd070a01b44d98a6f0c3e30a457280c7095a128467b881319dd047e027806f037204a4010802b094a047c09cc70b07f24cdc2a2411f8372013c0378129004212942ab946b079a04241c683cf01f2036401280cb01c600ac103936f0582047c0ef82270c1a30a208fc11d025a48340ae411d811a1b1427d8ae5074e17c41f5408d9dee2fc44d9406f804212942ab83cd01c603640dc80f9079e01bc08e808d17c20fe41fa8433023e02a42db8e471d0a43a40b981c9027205dc1c282ee827305cc4cd89e317e1047e01084a5011a10cc1e7811d00de155c1e680e3009e03641ab82550226057481d88ab208502360378021094a155c27f859502e60e140e68755079a013c06c808c823b01bc01084a50aae0f3402780d9037203e403184ff070a16540b981cd0eaa023608e835680df0084252855701b206e407c806f00c6023416386d680df038c01080d9079a03e437e84a50aae013c1e7806f23ae433c37486f10df20be48b386ed0a0606341c2859507f22d8c09c929d06ae121c72b84ed025a01d41e182f715c101be06c86d700430f34071804f01b206e41e782db045e08a411b8149023e008437c806f07150526a35936f025204241c683a5153602fc0e280a90012057451e8aaf077a3ba2010c3cf046e08a411782db079a038c02780d901f2) (ReplayFast.packedGroup 6 0x39c0828ad9107a071408480d7263a04f40b985b704aa01d2084c5e1284611dc034911d097504161e5836b01ce1bb41159205046201fc00580bf020a04242f09423276a4a34047868908ee01a425d824d049214e418384ed0b5a34fa084c00b079608ac1b586ed01ce02fc08282311ed651ac11c807f010e035c4f58703263a0424130827913e5042698e946b0dda4e640e28ad9021104f614d827909d9042605f87031ed6041413089f3165206247ee41059fa6396419b8f9681cf51ac11c9205046201fc1e5800b01ce27ac1d291fb056e0a6c9cc81c50bad039e00585e128464ed4047868908ee01a425d824d0a72044a06fc23900fe0f2c00580df02d2032407380eb9daa4842073ced501d9037e1b9823928760f2c00589eb01ce037c8ac8047001a032407580ed85ba3ba2075ce630d8e413a073c3a523f601bc5fc846a81c3002c06f40d981c20f2c06c92270e4e4aa400d8385064a45649b78109005601ea06cc3cb01c2036489d853f037603ac073883f055d03ae1b583cb01c214fc25280d92276002c8ac936f0aae00347748c29060e00bc05d933b12e2184477b40e1879644ec00580e1182e495408940e1879644ec1d240d981c203641e5913b022503869138e2e81b30f2c1b580ed2276002c0708c17017603641838be281c303b407080e7879606f400583251da23ba406f853511f217ac1f786851dde3bc477a80e90d961d2c5148c3f1dd63bb4052881281c30d7c8ac40df864a3b4447c8ef1005e3bda064c3cb001601fc118822b06d60ad429d9447074a032439b86bf01310326434800b2816009409483250a6a032206bc00b06e608ac3d582b481933b44774817d1ddd02ee124828b0cea1b02032c24d196e0194079824d276a008440a8165046247241b940b1902a0194079824d004249bc8e48105276902ae4e8858916b1029e06f8187178d02762a08cc481170dec05d40678e5e1cd2032c24d02ae0a1401081c70715011e3c3846480830c0c13089f68077096c0a2403380662cfc2d08b388067169c2d18b58802b01949948e8d175a00cc9468c33004639fc01d80151b0e061c0238041135e077c61b83051c8101061c59155239d0056011801507a900ce019800b134100ee8e493290d82103c0ed40339cfe397c011816d06ea33744d08033008200ea032c023001644944d040479cde39fc6c388c10602077a020c0231cfe098c61985e110d2268201dc0db002a4f9c6c38c33030e022c43a80a71ca21e5440783ab05f60c149978e40806739fc12e8e5f19ba036c00a8d871d1a0a5c02380f3284600cc353803b1cde0534180822103be0b2c3f187fb22020cbc02781750416070402089b2807739fc7468cdd052e097406d81650dee00ec11c836b04623aa40208e410d8e0c14518403b8ba2115c091815b082a3a74167898c806700546c3804719ba397c746829723924e6c0198025022a00ec09e81e502ca1c3c5058122808f337472f8e8d052e39fc6198c17030e49444cd40339cfe258c0b78c33182e061c5b8899a802b51ac083809d002a39fc0058e5f19ba00cc0328e6e80673a3466e829716ba30cc00a8e7f04c6038411082cb00663a743fa81a51d4d005600a8b5d18650056a35831f1c820c64737800b1cbe09841d6833d002a337414b8e8c802b002c72f822128d60bec0af8cdd01b60b2c3ef8797019200cc74e87f523b60d6c7538ea30ba216ec00a806680671f843c787e700663374023921b0d9a3a4c2798ea280cb51ac17d800b1cbe036c4328e411d1a2d7410d825f052e30cc03181a50596115c75387e30fbe1f843fa87c30f2e1e3c74e81dd0192486c245861301563a4a00ac00b1cbe038429e814300ca055400a87591cde041c9d582fb0e1e0c6c73f8e411d1a098c04e8cdd052e018c16581a508ae1f8c3ef80b11d4e1f0c3cb8acb0fea07740648e9d0c26122c055c1d91d310276076843e80c7038414b87cd27fd006600c853f0e6e018c27f8019015603ac00d841d05f9018e05587550a7e006603184ff0a9e17bc26e93cb015602744ab911d2776508c4248b0308aa19fc3458677034217e400583cb05760bcc13d85410b22039c331801880c7068411b84ff0aae17e42a785ef02ce002c05580eb00c603cc09183cb04221d5413984df076a09f494084871dca3b646cf8f071e223c04946814d083e1b2c06b8cf684e705cc1d785e080c7068411b84ff0bf2153c2f7800b015603ac3aa8273109211fc1e5848706a211742d785d90a822c7c0a98a8116661b0c38a8ab70992018a139c4870fa1068627f85ef01561d5411b84ff0bf2153c2f7800b04e6447458193bb0cee508c6118849056e09fc2a082890caa06846a08ba117fd0a262ec85bb162509fe22e85af209a1b2c0a9427389fe03ac055854f0aae08dc13985ef02e617e413f8d2b07150a0e3ad924484ff508c243845d04f71504233427980ea0084487869a84e717e42f782730e760e4433c86811a560934347847d056e0c92139c5f90bde09cc24381131de909ce004868f082248344028ef51de63bbc776848910b108de27f85570a9e17bc05580eb0e1e141404e86f3046e1d540b981670e1e139c2fc85ef001606ec0028a2106de3b5419480bb098609c651c8f00846f13fc2ab8167037600141b784bc845f40fc73f819f1a89011e0238cb48453)) (q (ReplayFast.packedGroup 6 0x55a090c76706ae14fc07883850b3e1a4c2e08b7d013a162405088510efa20b44508891019e04840abcb0902e604cc12783b301b1048638785c116fa1cec1759229061629a4a0c803c81e31d9c34991930a7e18d407889ef0c6a14f41ab812102972db45be8487099216242b087770efa2b84450829f1122033a090c1f9044a18d4581855f223a191c9ce827b0b2222b2078c7670a7e18d429e835716120e840a58b6d044a07e40788ae10726201c41c88c9022e157c88e809d05722fac2dd81071b5103c63b3853f0c6a0d5c0a5822508722db458483a101e20da4090849514d20e74358824312ba2024405877d02ae16242c88117223a09ea0abc6930a7e0eec5c98861022e110458141218a7e156431a40f18ece14fc1ab8635029608945b68b09019e156434980f1112e525c448827b0b12447408b40f185ca1d9c29f863508720e848b290d312ba04841c084ed01b219b402984950bb6113408b80f107ba2c0a0a5c767232627ba0a4c635001601920a2c731176d050e1de8405018e3532059c1090b8602ca071d2a90e4e0bc493685c30a0e038c9438b7f0411050639382f124da4bc428380ff00f504f61e493d882731014094c3e31d0d048e0639472823b11242648693080a11e408ac83b0a3504162d8805d8e46017439e8104821b031c3588499054a1b143eb915711150426084854f0b2a170426e8533168617ea084c5950b824a4c43986ed175617f47d2410585ce0ee426490c50bb613249c840ffa4be020c92e40f38b8605e2048c09102c503ae29980eb091a2cdc8db8ab881db320481981891bc103ae0a48e6d1ce2143473440df8672037a073c0971a1103862c48ebe81bf0c5401640dba54e48d408740d98eba28aa06bc1e90b39032e222856f057903260638aec817726f40d389d8816b2ed4764829d19cd029e0538ad48167002431a40a78ece2b5a050c589064d026e1b8836f000902466388d21052634ba046c68b04b2095c21b407582ca0032028c0db04420142034d02503123762028c29722d901360c581a3034a3322023c3451dc100ee54685b5150900be0aa814d1c09004669386cb1a8100361e5804700221784a11800d02462004079808f0d1200bc1fa86a7291e521c6958173009a0e2a017c04700222004a11800d02b500460068069008e51ac1e5800b06e600440e2801b070a1294017803b0f9645e492a82b709da02740638cbb17fe06246a2403b80360e140b985c30ae6170431c83a5013a08bc01d933b0906164413d403b89da0c1ca19402f982e02ec01780d709da0c1c04e811328650046006837300d2011ca3583cb00164aa400882850176019452481ef0d4a23ac086830700e90046034800d00220244252841506e64aa4023946b0796002c0508173149230dc1d2803700760e9404e80511a7e0994248903880a30c1c25982ba80770f2c0b992a9273606ec47d800b0cf21a04345809b0076051400182b5021a0454114834900a21f6c03a857511f20ff41f481cb15b202343a58b6a814300341b992a900d20f2c00593290f9630dc15b809d09da031c34a8d2711da1ec2048c00d01420dca008c091002206eca1d80a1a55214fa048c0110376006a017d32903b500460068069008e51ac1e5800b037a00140088be1120e1054216802f27320682017c5d128d60f2c01780a723f60194908402f86860f2c0bb8ad9011a02440d28d491a8600bc693409186860f2c69f90ed2076410c81b903d1bc60ec4022822310c502360bb81411fbe41046f5905b1a8e088c0a78c4c80d31eac023c047251a011c079808d07de00341f0812307961bdc00580910142035c03490d10b362012050c00b01660ad402380f3011a1a141f083cb02d2028490883bf136629bc05a8fe51fc6122c69440b58d96353c14a8fb481430f2c05040b38122011c079808d07de00341e58169001605d41b988d702260f2c07981690dee4b4c05991591dd20094183888d27cd024602380f3011a0fbc00683cb02d21bdc005827501224cbc19681c3272e4b4c140890902020aec33e81c9022602ce1f583850341024602380f3079605a400582b50122044c050c4ed060e34fc2d690ec8123011c37b80a901e602341f7800d01fe0dcc32892a90222188c1c284fc811b011c006812301e60f2c0b486f70016023404880eb016a0284059832d038604e2059d28d0569028607983cb02d203ac06540918796011c37b800d011a03cc0b4800b01d62b6406480b30016011c00683cb0dee023404880f302d203ac22b8123082a17441488eef1d8a3b4410d80a11319032607983cb02d21bdc05ad28d1ad60f2c56c80ed25523b4477b802f0bde3bc2048c04701e61bdc1e5800d011a048c0b4800b21a24efc05a806901220aec06480d7a4aa052a065cad90165032676a920d0167288c774408d824603cc29a815b086602d401281290341011e00680d906e500361e5836b01ae003406f8535011a27ac1d28047016502361b580d700fe08c406f81c5001a0f2c0058169074a01a48588112801b035c1b580df0796035c902807f038a00340b480c926ea3ba41b582dd047208ac1e58307015242c43aa813f0ce20474371938e801b0f2c06b836b047208ac03f800b01c245640238025001a032407680cb0d8e023206bc36b04724814118807f010e0f2c00586ed28d6) (ReplayFast.packedGroup 6 0x463b3869306ae004403b80cf1122225c8b28019016e2df200cc0770ece008c1ab80110d26033c44880d928d6227c3bc91a700ea1a5c005853f0b2a027400c83e70cae09ec103911d172e17c403340d9802214fc011800b01b2045c2af85950be2063206cc76706ae00443498077019e224444b9165016f028404e407d875e052203bc0110ece14fc01181af06ae1a4c03b80b715c201f45be80d916120e841dc82e7245a063c405884b0efa1ebc45181910e8e0184368859b18a609ea06cc077036901f63b380b715c201dc008853f004601f45b685950b8d02de03b80110ece14fc01181b900160d5c30e8b0902b60ecc06c80b700fa036c13d90d1014a30ec62386cb01f2310a06dc5972636113c04b87a515a102de3b3835716fa118c099407780221d9c29f8023035e0d5c03b8a69263a027406380b700fa2db442485bb01b604c4570861d16120e8487140db99be0e1466e40b7818e2df40b980a108c61acc42a8ae10f720f0c0d54077813a1d9c29f922902e601f45b685bb00ed01f602b810880ef14fc01181bb224600440dc800b00ee03e42f88fff0d8e428c35d82b480ef14fc01181bb224648a40b981b9001601dc31782b503023b6a03bc76706ae48a458483a10a7e008c0b9939b0022002c1c285ef0b8233b45b6884927e601dc1d985dc80ef1d9c29f8023245205cc2e0800b070a2db42b981bb22462c2406c854926760904241827b10ee2e72008c7670a7e008c00583570afe16243a28591022e09ec06d84d1223a1eac04e859f0be217bc03b80cf0e1e140400884ed0c5a4cec99940118ece002c0d790e3018e2c241d6801080ef1d9c1ab8589022e036c29f8023037213442bf859104f644742f7884507ce17c49498b6d040e2e5c04e873d00161a4c17d807528d6019c42e882101c1019e30d8617039e1b146b240238ece0d5c34980f10b3e04845b68023019e1a5c1d38073022e027403386af036206cc03b8591030605fc06d827b121a2e5c03e8b09016e455c07040b785ca0e9c403882b07021884336819919ca126a03ec76704f624345cb809d0d2e033c5b6897d130201f48ce80d903aa052c336812f0f9e099c36386cb016e2e72097c1d510361fa4134830f061a193c32682e3025d052e3b3826d0f9e206c5328b9c80fb181c3b3809d130229a485080c700fa036446287810d221f3c223864f0c9a206c42690b680fb2db41d78815290a2b8203bc7670a7e03c4349835702422db40118697019e0e9c039811700ce0e143a3889f0ef201dc44b90d3113e1d9c078869306ae04845b68023019e0e9c04e859f16120b941c0866d08f22e7203bc767013a01f453480c701ce01dc67a40e7a142025a03ec7670a7e02748ce895301b205b42b9877504f601dc32980cd224a50a42608ced258e44b203bcaa5254e18e46468c19033201f2039c58922a22e4a033c76700ce2c241ab8023024214fc07883850b9e01dc073919d12a603640b681630296067c039932d0b9e254c04e8b6d173a10140b292a7273a0cac28f803c82cb028c7188c9b0eb101ce3b383570a7e03c41c281210046019c58485cf00ee039c8ce80d902c6052c0cf895300e60f5c1ea93ab0c72230c05186c72592317c71d416392a605b432980cd224a030c5fa414b819e34242c8827b121a2e5c0ea8cfb03e240a410081f281cf1d9c1ab853f01e20e14090802300ce2c242e78077013a033c1d38a69018e0f0c570881501b20b1407390a119fe33f4a378b2f0eb201f203bc767013a01dc53480c70296039e06d80e68297428468040778ece033c8ce8f5301b2164413d890d172e0754790899d20520f5a033c7670046033c0908b6d06ae14fc078838506ea01dc04e80670c422024425886b1146525c13d890d172e0386a3e8b9c80ef2df40b980e080cf1d9c1ab853f01e20dd41838023019e0e9c0908b6d070a173c3c18b9d082610147ac8eb91e8a16442b983b504f60b54353890d07ae3cc4a1486510c721b1c68640238ece04845b683570a7e03c41c2859f0e1e052c08b809d00462c2403b83b301b209040b1816502d20ee45708369191a0f5c5ce912510ee101413d83e31a063cec195890d033e4a9c32880671c7505a65b691371012202c43587b702de06a20b2c76706ae14fc07883850242052c08b809d00462c2403b83b301b2058c5b68165226e2024435816902df04ac0988ae106d20d340fa8b9c82d31d9c1ab853f01e20e14090814b022e02740118783161201dc1d980d902c6059489b88070fde06cc12083a10e721c3c17d8b6d12fa26040b48ae107461c8c17383410676085c6d88415094e10042058e971d324ce40c18c2e82d31c3c5b68369191a2e741f18c19080a4a9c7434165961202743878b6d077206540cc8ae106d232341eb8b9d07c64494202807d254e335a0b1c35701b6025c57f92a713260c5a06dc5910c8a09ea03bcb0907422db406d80770846385c759928d032501de58483a102b62b840988e2d1cfe060c0c280771855056e1b4802080472db414f83ad24522b8406d802314d242840988157818e190c00a414b8ece04845b683570a7e03c41c2859f0d2625f44c091930aba13242c48b93109e20e40ab829f05d60eb4914814b15c2036c93e863b14d21c8c098851b1c6e394420d81b1036607da0abc55d0ece14fc1c283570b3e))) (q (q (ReplayFast.packedGroup 6 0x5cc51180c700a238bc675405ba2160d5c0b9802122160274008805100ea056c51c865d0b6a3c0202cc07506ad00c612991ce800f00c441382772262114c22a82f9000d01460288355033a0f544ff802522d20082028c3d500a20d5416a82ad06aa27fc012802701de38a489d928d120a0674239887f246a151c1d281df00b23bd46af86c880b304ec088836d0afa121c51a405186aa391c1ea404b8b3a153c0f34045820e51ac1d682b8807f4eac3c3810701a900be1b48074805323ec5e0400d807e00341c2802f0b12039c01489a0807f00bc00685c5070a06bc2f781b90b12039c008809d0a8213b422480a1018e1ecc4288ba3160e318c1138a28806f43e47178604801b17141c285c1006e003401f85890ac500362e285c10ac600341c280290b122b42006c0370be217141c285c10b3e05cc12981b9001648a400682bb267600440968563004219fc37f828304e6120c1028152807f1eac04b4037805217141c285c10022027409685630a82028437f85890efa22841be8a29233a05cc04b8afe806b06fc3d586048053148c014847326de0ce447d8011177e04b41b48144805300a4017c5c50b82158a014c02f0a460e142e080290a460e1429585010e1e00bc946852d0b12012c2e089c70a1217442f8807500163c5467a8d9d1e1e3b8c76b815501ba00d41108d16805300f427f8471005100be29685230a5e14ac2e083850ba200bc01e832b062e303c0b99287067e306401b8c1500b6162418b850918fe1cc420d854b108e1ffc01f8fa501060114198820b1791011620b836507ca08743cd8dbf18c205ec792403f865e04d420b836507ca087411080890f363dda01bc385005e0c5c29191a3007a0e142e084ff005210cc25c844c805f148c1c2802f00ea1c3c8f5402f805e17c42968523070a1ccc0058589012e3c3c0258f151dae311c6ce8bf708321cc41108061047500be0ac800b0be214b4291852b070a170428481730f561bb402c832f070e01d40dd881507324cbc01780110ba2161c096803f006e1cb439880ed183a13fa01bc03718f606246ed403797fa00dc028840d180e30846368c97008a122c0a6822100d501460c48dcd1be636f4660822104c2018a01fc03f0e6237fc0c48c9c807f01a463c402f802217c40178ff52126419c6b39025007e0a5c471402f975e012c01b81af17fa1064053902b1f223fec6b6906d194a00bc1308050814f174468b802f029e3772014c4ff0d1a00a425890c1062d01de4dd81a7139101762c18a28809302d462d40238e3e075a00bc01112b2276408280be802302dc01185b1002204c426480170ece01245a8844914c6031c1e190dc809302dc01185b1002201740988723065e005c2848767023a293457785130786012417180cf075a127c0878e4a80930f0c09884c90b62234c05c922f0fda1c1439e863d11ea2d3485290fd1621004605b8023099216c400b8509119e1a4c0088767009212ac067870700ee0e6c17280a70542298c38f866a814f0b9438384c907fe0ef45a5828716a101de3b388cf0022012425580cf0e0e005c05b8509004615740a08727099216c43498aef1602112438f811d138a4f8c3254049816e008c2d880170a121a4c3b38a3d157e1ac4063844915b610144e28a6b0f161dfc31e86c70c7e0a642c2913f014e353455a870b2455008e46780110ece01240118b41157e019e2e192a8804701240338017016e142446780110ece0cbc09880770b8602cc0058e85149a0f0c0118aef0f76396c1628a0c80470f0c356802280ef01243b38b4080cf1d9c5a84049802e02dc28488cf00221d9c2dd804900ce0cbc09880770b8602cc742812314c501de3b3804916ed019e03385c316ed019e9548ada809302dc2dd80170022142400488cf0ece101402480670b864aa431a8a3d001638bc0638d2f1ac61b1c95b8d7280cf012405b84050b76005c28488cf00221d9c52c8acd028212ac57b80cf077a2d2c429810c809302dc20285bb0d5e005c28488cf00221d9c197813100ce012452c40678b8602cc0058e851cc23a6c36392b71d55005e05b8509119e00443b3910b153a489c2e183850dc6005c0338b4115ee2b345bb8405077204c403b4067802e0044885859f244e02dc3b380d900ce2bbc02e8abe81b32b6c02e8b0080cf1124008910b0b3e02dc349847910a2176a00bc0b70a120044467910b0b8649cc2588413250e1d9c91480cf244e22cc35f8377070a03645a08acd16ee286c202813100ce3a645b98ca1002d03663b39229019e1c1c00891fd072a2a74388910b0b3e489c05b869300e627a44d689cb0262047205bc8cf00221d9c05b910b105e489c35f85c316762d6c06c83772452285c67089d30b120d8c05040d996b62b242cf8af305ce0ee480f82b2816f233c0088767016e02a452a40b78ece02dc59d80110152233a05bc0b7119e0044349876701522bcc5b383ff04860ef45ad85c325521d54564871113a607ec151895c816f233c00887670152002406380d915920f0c05b91c9075a0bac4e98a170752179a06cc0a901c502de06780a916ce0cbc0fd83c313a602dc71782192142079c2b640b79a360fdc57d92071a2232f41818d3480470b9c01140778b9a04a2011c8d3232e07ec01187f080231d740084067a8fa4e2453240238d8e522200cc07508d1) (ReplayFast.packedGroup 6 0xdc444803f008a15c458080c915da2bc455d84050e3e04ac10f4045957604ac0228a611496294c20284490e3e13242a98ef906f2159a022cabb00920d1c1eb403f95ea2d6452b8b3f02862dd201bcabb025600dc36f86dd0db2005c57a8b5914ae2cfc5ba8b1b048610149ea8114802f1614523801707fe2c3a01bc03715ea295c59f8b751636090c1de94530c12341201bc585148e005c5878b2b07061762011c03b0e4e4aa41c285c324aa00440548737251a43e48508e2f006e4acc29e811f062e27644f389d100ee0114011403b805e02a40088003009e04b405f804b007602fc01f858900a2015410792f1250e0b7477f405194c2292c6598a52809f02fc85080d11c5e07e41eb83d528760eb418c803b05ba15b2001c00b0022391c02780bf00a22aec008804f017e4aa42e1800302e5014695485c3000605cc05492a725520e1400182c105d24844028831701f613d2028c9c9133618dc4da404f8022000c054832f05ba07e4025847b11664a9c2b6803a8007003c3aa83850b8602a40a080bf21d200ec00183c9075e2cbc09f804f0b1200fa001c00f0ea61a04418926b07160084258878714f6000a01dc9c913ce274401d899a809b02a431c872701fe2212025c5c30eaa42c4377945c806f00dc71781e6808b27642c289c0807f2d6452b8b3f00762dd2007c03f0e4e1c943788011008a003c079838d226213c4a2d8385009a3a1405f83cb009e012c02f899a809b1bc40079131049a01143938725009a0f5c597813f02a101360078727008a1bc4392930d02a1003e378803f009a003c1e5838b053609642e183850bde05c408392b4801f1bc416387250e4e22cc01f804d03f20144a1d87870a921bc402280310022003c39380bf0146266c4e4803b13cd0146392803f03f21bc4163804d008a004439383ad106214841b7823d04b214e405f82df0d7205c41288107140e303c4cd89c913ce19bc4e0404d80420eb4392872711660114008800f009a01440988061025a28c4525835d273d018601f804d008a266c02887250e4e22cc00885c3070a4bc4107804f00bf162452b4051802207f2026c7250e4e22cc00880bf009700841d686f1008a00c4008800f0e4e04c41e18cd51cce031c5a48a84808b00fc37886bf04a6499c48885c3008a025489192f900fe4bc40804045807e24442e192f104a61afc137403f8da61c9c11a803f0022003c5c2806d00762d1a01fc6f1007e4552007c7250de21b4c0078045058e2842022c00f0e4e1c9437882c7141227f450b8a13008a27c406383c303f600c468d9207284e34d43978d54806300c48509130808b1c9c00787250de20b1c4fe86bf04a64554933910b1166012c2e183851316283c9438589027a0404027400f8de2003c35f825324ce011488585c3250e012c0808a24809701fc16b930a808b1bc400791550da600fe01f910a801f1b4c3938725008a2b0c0078b5f14a20f0c2df8b60808b1c9402285d90b361c9c39280450bb21bbc7e482b300222b1c59c8a5301560f0c06380e71aa101163938725008a2b243b38ac6808b00443508a53167208fc5b2403f808618ca01dc1fb0d6e083200bc01115cd00262d28b6f0b6a2d1a000c0010102057c0dd855a800300242fa84f30bf2005c00085ef002211fc4e889c108ba16ec4e440178002002427285f50bde06dc2bb801106ae274495484f1002d0026000863307da00248fa403380662dbc5538b6080732d1c5c28a5b054e2d82000c71d0002008403a80058aae026a000c03b09ca057c056883d00164a9c47c85d10bde01142bb803f009613cc2ab80050022084402684871dca3c4476c8e251e0e00040a380e9007203da026d10b1c5d012e95380ad0bde23e4022804d11f202b42f78045032d00fe47c80ad0bde011404b8ad080770c6403a402f80760d5c2ca859b04f6004409683850afe150437f869d00be0144025854f005e02fc01f806100fa0c745834061a1a228a41d480a518ea1cc4642403f8b2a166c02581bb0372153c1c2807506de018403781b500e214cc01f8be1039901860b98b0714724872017c02f0041017e2cd803b04f6004409686ff0b2a158c1ca82050b6a0272028c03b0b2a121c1ab859b070a014402f881522761acc89e92c904b2008452e807504d5017e1c285950076121c028859b04f60d5c00880bf0612002c742805f00ca3a048688131142a322202fc59500760e14243805126520d5c008800b037601948fd82eb245218ec27686fd012101461ab8011025a05cc77a8bc502261bec2fa805f06d209c201dc59b0b2a02a407c838500a20e54008812d007617645ac86ff040a018c59c403b80220e54954910b025a1bfc0fc800b0bea3a141e58e2f0076291c52b806924a500ee09686ff255202fc38983950afe01ac0308173250e12c41d6820f082602440758b490075018695484f105ba0184780406b86ea0b9c1db817321ae3bf42858e1880a30e1414d805080d315ec52b40618b622bd202dc01705650146008812d0b2a166c1c2805b00a20d5c03b80bb136a266c95480bd0892090c35e89e71356136c39081fb0aaa0edc17387f10c4901461c2859500b600440288385255216540b982dd00c238bc8e280211e024c3402640638b7616d45ac40618b2a166c1c281e7009613bc189887e80a3016c008809d09da)) (q (ReplayFast.packedGroup 6 0x27458382e7007e0e84916880710161fbc41c87b70aca0cec0d68aa906b21cc401085190a2e0ecc249848f0db628a434f8d74802704b4002875b16d5001600280130cba00160008005065e042491f4005865e042400240018002006405f93f7004900ae2c78c64804f1ca488c81ec804b02fc02b83df0a7d000600080198ac6004e0019214800f1a64550800b1701000605f80250a821654033804b000e00040968b6b16aa2c1c533871500261c3c1b483e3007e2e6c1d08405103228a41208019101220ec44f837f070217b436f81530a2a146c322853d0e62067c01a8d3680331ad4304886b2716524c0138b30802700040338a67025a2dac38a8007160e2d544bc89750b2a012c37f8aa905ca0e6c5cd86090d6a1014015803100162cc434e84430032097416a803f0b22525c8308ff126e6227c44e8245048e20b4435860b169e030443684cd0026085200cc007003100c65b58b9b080a1824583839b05ca04b438a8a6712f225d437f8b950ca2524c08d8867217a217c44194110c32132c2668a2903a6074416a8ff307020b341238012805716543ab87bd082210bc15880850eb213fa00cc067160e2aa41cd8b5516d616543c1803f076a104c5cd84051dda011c00c8020800f019c096861d102a1654003854116d62d544f68aa914522e6c0158b9528224e24a49402b96d62d545cd84050e16002c1f18b31259201742c88c9880030a4403385950a822d54063802b0c3a20541788031000e27b40b58037007a0004964805d18121644598400180ce007c2ca820707b200cc6878ccb032a33ec00083cb28d613dc683403d8c724dbc98985e2806f27b46a8859102a6081c1ec8d11006707cc041925f098500ae033854116aa2dac2ca8291025a1bfc5838a230056202443589ed18ba054c1038b9529262e6a015cb0712ba00fa013c207172900963698b610c6613440128a93004e010c00d86ab0d7e2d1c88e8a5b170a16ec2028b21018e525c22184a8804f15045c540259c8a14fa00fd24513d9007640a83af057d002e38586a303fe43f41fd800b004a009c0f0802b0b32166c019803709aa134c00e801f049602bc240843b01fa1fcc67883af007e05cc2e58b22806f43f41fd80250e16140c60d81fe805707fc0f082d90b15009e01281ff21fa0fec013859b0091009e87e800b0082009c227867f0d0e07fc11981eb171200941fd86a3009200cc01580d723f6032c2e58ef525e20ed2013c1ff21fa08cc02081eb004e0fec38586a30b1a030c21d874c804b0464020800b21fa1c2c486804f098a021421e8431006e166c01980450eb2009402680510b92006c01e40518dd602048af80cd0335013e0ff90fd046619640ff90fd0466010409b404d820e0d8439b85c9178901160ff81e107f611446c884ea8083010486180450b36166406b800b00661b4c5b78af902662872022c1ff21fa0fec0228049983613fa022c1ff03c61c2c0928127003e0314109404185d607fc0f190fd04660fec32c8c1b087610c484584eb011a100c047948c8017450429f9141000b1b4c04f40018022155c252800b0a9e00fc00081bb0bde17d40028041000601143e88525109228e41018306808b024c0b98f01251a28e43c983068083153c001804a8017153c0018357001601140dd804905e20d2c0248005000212f4005804500060dd40dd85ef0bea17e40b3804f10920d340c0932f0bae014409685af0b661cbc7c98e0f008232b2024c0010bde17d42fc800b000a3a14024804d0a4a16cc029862f017e0ccc7538c3503123622029c5f50bde0004024804d02ce002c0dd804f000610f4571902d263a024427640518bae022a026c00306ea0132027c00306ea1f44026c011011501260058045000606ec2fa8549251a001c2438e850bde065a002c0490376000c00280588097196c2d4404985fa47c41e5804900961c3c008853f025a1cdc8e293f90e4a1d4c28e80710ce20c4431587690075012e025943b0159012e1b4807501e90126417853e808f008402c83d4808b0ebc05840438c92006c02180d280772e0452d8b4716de00ec57c403f86ae00f600180f480771a641ff40378e160fec31882d909f9008e0078460800700dc0118003244e1afc0408087191635aa011c0370046000c54e92272216003c2e186bf0e6e00fc1eb803d094a06eca15822d007500fe01b802300062a74913910b070a4ad400785c30152016c01f83d5094a0dbc03a403f82c20c641b983b504560b0a01ec011025a05cc78c8731008d00de0118003153a442c1c292b50dde1b8c27e800f006e014c16a812702c2057201bc433001600f2011c0a90006489c88585ef0d7e2a7400783850b861cdc2ab855900464a340298495006e01fc115803b8a76026201bc3d5278a0c640b9831700b5008e2ac85570006442c2f784950216014c6b540038006008c01d92a90b861c9c97882f1009a01ea011c0030076477c9544003804600ec95483850b864954355867100060044054926d006e17c401f804b008a0124028812c809702a4008803b24aa4aa42e18385004649b400186710d5600dc2f8803f0e8216244da8589133616241ff89c8807f19c457a8a57167e00fc1de80c7116a22246a88d4f1a96116458d4037806e0392024c3bd1dfd01162b88b0101922bb45588af0806f167c39e87450e82) (q (ReplayFast.packedGroup 4 0x503403640058002001c00285891371001e0039231074226e2003c39513720ea40038541223e007a009c003282900360019416800f150451440058a8227b429f85410002001c22b800516aa18a489a80a0800f15040098b6b0a9e0034003802f0206133c01480270629001e2a08b3100262dac2a7800d000e28b401780de800f15040098b6b0a9e00340038001025a00bc37f85fb10f61d1c24e82c88027000400380730dfe04b2003c5410d3a1a64002cb3100162e52000c01d00020cbc0028019000e191445980130da62d84098911d0b3e16645a3801515f20ee4010807914b5005688e8023003618ca003c6d30026005401f802b000e04b437f8001063a2be2010c013168e00145b08a9d0dc604e45c2401d802648fa00ac6d3003213440098005000215045c5800f086a2a4c17186330036244401c400780261b4c00340138026000c2b14013800a000419784d10b2a004c01280210a822dac098801d005a00540a9401d8026009400080050a822dac09880210b2a0cbc322800b055622cc5ca801d14520ea401883ad15520b8c5a4870902362e6a018c09d22aa13b4955887c803b027439c801d075e13b49558156802b164400a83af280e01746194025801e4692010c00306ad004e000812d0e2e001419780031472012c00981310a82) (ReplayFast.packedGroup 2 0x44000855d000a001c001800f0da6027c0094007800a00042ae8007001a02fc00481050006484a004c005000e1b4c0018b60800f001400180090c06001c3a186d3000a000c4178001168e0ffc52d4009800a000c41780010aba1d042c08017001600ea003c0010aba00140018009105e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31245 : (runProg 6 (evenMask 217) (s31245,get4 s31245 0) p31245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h13 h15 h62 h64 h78 h79 h95 h96 h103 h106 h115 h120 h124 h126
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31245 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3587,Z7683,(R u1 Z8 1)⟩,⟨Z944,Z5108,Z944,Z944⟩,⟨Z1770,(R Z6722 u95 95),Z1770,Z1770⟩,⟨(R Z2504 u128 128),Z7159,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u68 Z170 68),Z3833,Z7810,(R u68 Z170 68)⟩,⟨Z1121,Z5362,Z1121,Z1121⟩,⟨Z1973,Z6837,Z1973,Z1973⟩,⟨(R u117 Z2745 117),Z7254,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z387,Z4344,Z387,Z387⟩,⟨Z1300,(R (R Z5577 u115 115) u120 120),Z1300,Z1300⟩,⟨(R u106 Z2185 106),(R Z6937 u95 95),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2948 57),(R (R Z7367 u13 13) u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z666,(R Z4727 u124 124),Z666,Z666⟩,⟨(R (R Z1472 u13 13) u61 61),(R Z5839 u120 120),(R (R Z1472 u13 13) u61 61),(R (R Z1472 u13 13) u61 61)⟩,⟨(R u62 Z2351 62),(R Z7044 u95 95),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3341,Z7520,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,Z7715,(R u65 Z26 65)⟩,⟨(R u4 Z987 4),(R Z5179 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),Z6743,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2600,(R Z7183 u13 13),Z2600,Z2600⟩⟩,⟨⟨Z228,Z3878,Z7846,Z228⟩,⟨Z1151,(R (R Z5408 u115 115) u120 120),Z1151,Z1151⟩,⟨Z2033,Z6871,Z2033,Z2033⟩,⟨(R u53 Z2763 53),Z7281,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4499 u120 120),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1334,(R Z5689 u120 120),Z1334,Z1334⟩,⟨Z2221,Z6968,Z2221,Z2221⟩,⟨(R u57 Z3014 57),(R Z7402 u95 95),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4792 u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u62 Z1510 62),Z6022,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2402,(R Z7066 u13 13),Z2402,Z2402⟩,⟨Z3418,Z7578,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3726,(R Z7738 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5231 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,(R (R Z6770 u13 13) u95 95),Z1871,Z1871⟩,⟨Z2668,Z7211,Z2668,Z2668⟩⟩,⟨⟨(R u15 Z290 15),(R Z4046 u78 78),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1182,(R Z5463 u103 103),Z1182,Z1182⟩,⟨(R (R Z2080 u103 103) u120 120),Z6896,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2869,(R Z7304 u13 13),Z2869,Z2869⟩⟩,⟨⟨(R Z545 u79 79),(R Z4608 u120 120),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1367,(R (R Z5729 u103 103) u124 124),Z1367,Z1367⟩,⟨Z2249,Z6995,Z2249,Z2249⟩,⟨(R u64 (R u62 Z3172 62) 64),Z7442,(R u64 (R u62 Z3172 62) 64),(R u64 (R u62 Z3172 62) 64)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4845 u78 78) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u15 Z1569 15),(R Z6280 u13 13),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2428,Z7096,Z2428,Z2428⟩,⟨Z3489,Z7624,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3778,(R Z7778 u95 95),(R u4 Z153 4)⟩,⟨Z1088,(R (R Z5303 u115 115) u120 120),Z1088,Z1088⟩,⟨Z1943,Z6802,Z1943,Z1943⟩,⟨(R u53 Z2724 53),Z7235,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4237 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1235,(R Z5507 u124 124),Z1235,Z1235⟩,⟨(R u106 Z2163 106),Z6915,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7348 u13 13),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4678 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1416 u32 32),(R Z5798 u120 120),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨(R (R Z2318 u13 13) u61 61),Z7018,(R (R Z2318 u13 13) u61 61),(R (R Z2318 u13 13) u61 61)⟩,⟨(R u64 Z3269 64),Z7477,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z897,(R (R Z4886 u78 78) u124 124),Z897,Z897⟩,⟨(R u65 Z1698 65),Z6526,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,Z7126,Z2472,Z2472⟩,⟨Z3546,Z7650,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,Z7692,(R u1 Z12 1)⟩,⟨(R Z966 u115 115),(R Z5139 u103 103),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1790,Z6727,Z1790,Z1790⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7165,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z174 68),Z3840,Z7823,(R u68 Z174 68)⟩,⟨Z1125,(R Z5386 u120 120),Z1125,Z1125⟩,⟨Z1982,Z6845,Z1982,Z1982⟩,⟨(R u117 Z2750 117),(R Z7259 u95 95),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4355 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1310,(R Z5585 u124 124),Z1310,Z1310⟩,⟨Z2189,Z6942,Z2189,Z2189⟩,⟨(R u57 Z2955 57),(R Z7378 u13 13),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z670,(R (R Z4757 u78 78) u103 103),Z670,Z670⟩,⟨Z1490,(R (R Z5847 u120 120) u124 124),Z1490,Z1490⟩,⟨(R u62 Z2358 62),Z7050,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3355,Z7529,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3682,Z7721,(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R Z5189 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),Z6749,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2607,Z7189,Z2607,Z2607⟩⟩,⟨⟨Z250,Z3882,Z250,Z250⟩,⟨Z1156,(R Z5414 u120 120),Z1156,Z1156⟩,⟨Z2038,Z6878,Z2038,Z2038⟩,⟨(R (R Z2805 u120 120) u126 126),Z7288,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4524 u103 103),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1338,(R Z5695 u124 124),Z1338,Z1338⟩,⟨Z2225,(R Z6973 u95 95),Z2225,Z2225⟩,⟨(R u121 Z3041 121),(R Z7414 u95 95),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 (R Z728 u13 13) 15),(R Z4799 u78 78),(R u15 (R Z728 u13 13) 15),(R u15 (R Z728 u13 13) 15)⟩,⟨(R u62 Z1520 62),Z6178,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u15 Z2408 15),(R Z7073 u95 95),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3427,Z7584,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3732,Z7751,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5261 u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1885 53),(R Z6776 u13 13),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2675,Z7217,Z2675,Z2675⟩⟩,⟨⟨Z304,Z4143,Z304,Z304⟩,⟨Z1192,(R Z5478 u124 124),Z1192,Z1192⟩,⟨(R u57 Z2095 57),(R Z6901 u13 13),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,(R Z7320 u13 13),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z555 4),(R Z4634 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1376,(R (R Z5735 u103 103) u124 124),Z1376,Z1376⟩,⟨(R Z2266 u42 42),Z6999,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3211,Z7450,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4855 u78 78) u103 103) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1643 96),Z6342,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2448 u103 103),(R Z7109 u95 95),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3498,Z7636,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3787,(R Z7784 u95 95),(R u4 Z157 4)⟩,⟨Z1098,(R Z5311 u124 124),Z1098,Z1098⟩,⟨Z1954,Z6819,Z1954,Z1954⟩,⟨(R u53 Z2731 53),Z7241,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4244 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1265 121),(R Z5529 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u106 Z2169 106),(R Z6922 u13 13),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2934 121),(R (R Z7353 u13 13) u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4696 u115 115) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1421 96),(R (R Z5811 u120 120) u124 124),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2322,Z7024,Z2322,Z2322⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7484,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z908,(R (R (R Z4895 u78 78) u115 115) u124 124),Z908,Z908⟩,⟨(R Z1734 u42 42),Z6622,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2482,Z7133,Z2482,Z2482⟩,⟨Z3566,(R Z7657 u95 95),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R Z7699 u95 95),(R u1 Z17 1)⟩,⟨Z970,Z5158,Z970,Z970⟩,⟨(R (R Z1816 u103 103) u115 115),Z6734,(R (R Z1816 u103 103) u115 115),(R (R Z1816 u103 103) u115 115)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7173 u13 13),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3861,Z7830,(R u65 Z207 65)⟩,⟨Z1129,Z5396,Z1129,Z1129⟩,⟨Z1995,(R Z6853 u95 95),Z1995,Z1995⟩,⟨(R u53 Z2754 53),(R Z7263 u95 95),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4359 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1316,(R (R Z5660 u103 103) u124 124),Z1316,Z1316⟩,⟨Z2198,(R Z6950 u95 95),Z2198,Z2198⟩,⟨Z2999,(R Z7385 u13 13),Z2999,Z2999⟩⟩,⟨⟨(R Z676 u13 13),(R (R Z4763 u78 78) u115 115),(R Z676 u13 13),(R Z676 u13 13)⟩,⟨Z1498,(R Z5856 u115 115),Z1498,Z1498⟩,⟨(R u62 Z2368 62),(R Z7056 u13 13),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3375,Z7557,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,Z7727,(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R Z5204 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),Z6758,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2611,Z7195,Z2611,Z2611⟩⟩,⟨⟨Z270,Z3886,Z270,Z270⟩,⟨Z1167,Z5430,Z1167,Z1167⟩,⟨Z2052,(R Z6885 u13 13),Z2052,Z2052⟩,⟨(R u53 Z2810 53),(R Z7296 u13 13),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4540 u103 103) u120 120),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1346,(R Z5704 u120 120),Z1346,Z1346⟩,⟨Z2236,Z6980,Z2236,Z2236⟩,⟨(R u64 Z3071 64),Z7427,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4817 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1531,Z6224,Z1531,Z1531⟩,⟨(R u15 Z2414 15),Z7078,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3458,Z7595,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3738,Z7759,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),Z5278,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1907 117),Z6783,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R (R Z2713 u115 115) u120 120) u124 124),Z7223,(R (R (R Z2713 u115 115) u120 120) u124 124),(R (R (R Z2713 u115 115) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4175 u120 120),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1207 u32 32),(R Z5491 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6906,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2917 57),(R Z7333 u13 13),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4658 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1390 u95 95),(R (R (R Z5744 u103 103) u115 115) u124 124),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u106 Z2272 106),(R Z7005 u95 95),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3258 u128 128),(R Z7455 u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z873,(R (R Z4872 u78 78) u120 120),Z873,Z873⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z6370,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2454,Z7115,Z2454,Z2454⟩,⟨Z3531,Z7641,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3801,(R Z7789 u95 95),(R u68 Z162 68)⟩,⟨Z1103,Z5333,Z1103,Z1103⟩,⟨Z1963,Z6826,Z1963,Z1963⟩,⟨(R u117 Z2737 117),Z7245,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4302 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1274 121),(R Z5555 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2176 106),(R Z6926 u13 13),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2938 121),(R Z7357 u13 13),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4711 u120 120) u124 124),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1432 96),(R Z5820 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2334,Z7031,Z2334,Z2334⟩,⟨Z3317,Z7502,Z3317,Z3317⟩⟩,⟨⟨Z915,Z5064,Z915,Z915⟩,⟨(R u106 Z1743 106),Z6694,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2489,(R Z7139 u95 95),Z2489,Z2489⟩,⟨Z3577,Z7669,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R Z7703 u95 95),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R Z5168 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),(R Z6739 u95 95),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2582,(R (R Z7179 u13 13) u95 95),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z214 65),Z3874,Z7837,(R u65 Z214 65)⟩,⟨Z1140,(R Z5403 u115 115),Z1140,Z1140⟩,⟨Z2002,Z6865,Z2002,Z2002⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7274,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z440,(R Z4410 u124 124),Z440,Z440⟩,⟨Z1326,Z5680,Z1326,Z1326⟩,⟨Z2214,Z6961,Z2214,Z2214⟩,⟨(R u57 Z3010 57),(R Z7390 u13 13),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4769 u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1506,(R (R (R Z5863 u115 115) u120 120) u124 124),Z1506,Z1506⟩,⟨(R u106 Z2379 106),(R Z7062 u13 13),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3385,Z7572,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3719,(R Z7734 u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),Z5213,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),(R Z6766 u13 13),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2636,Z7199,Z2636,Z2636⟩⟩,⟨⟨(R Z279 u78 78),(R Z3980 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1178,(R Z5455 u103 103),Z1178,Z1178⟩,⟨Z2071,Z6890,Z2071,Z2071⟩,⟨(R u53 Z2820 53),(R Z7300 u13 13),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z540 u79 79),Z4592,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1363,(R (R Z5721 u103 103) u120 120),Z1363,Z1363⟩,⟨Z2240,Z6986,Z2240,Z2240⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7432,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4825 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u15 Z1565 15),(R (R Z6260 u13 13) u95 95),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2418,Z7087,Z2418,Z2418⟩,⟨Z3467,(R Z7601 u95 95),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3756,Z7764,(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),(R Z5289 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1935,Z6788,Z1935,Z1935⟩,⟨(R (R (R Z2717 u115 115) u120 120) u124 124),Z7228,(R (R (R Z2717 u115 115) u120 120) u124 124),(R (R (R Z2717 u115 115) u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4212 u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1216 96),(R (R Z5499 u115 115) u120 120),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2123 121),Z6911,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),(R Z7340 u13 13),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4663 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1394,(R Z5792 u120 120),Z1394,Z1394⟩,⟨(R u106 Z2281 106),Z7010,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3263 u95 95),Z7470,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z887,(R (R Z4879 u78 78) u120 120),Z887,Z887⟩,⟨(R (R u96 Z1658 96) u128 128),Z6456,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u64 Z2466 64),Z7122,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3540,Z7646,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3808,Z7800,(R u68 Z166 68)⟩,⟨Z1114,(R Z5352 u103 103),Z1114,Z1114⟩,⟨Z1968,Z6833,Z1968,Z1968⟩,⟨(R u117 Z2741 117),Z7250,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4312,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R Z5568 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2180 106),(R Z6930 u13 13),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2944 121),(R (R Z7363 u13 13) u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4719 u120 120),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1458,(R (R Z5832 u120 120) u124 124),Z1458,Z1458⟩,⟨Z2345,Z7039,Z2345,Z2345⟩,⟨Z3333,Z7510,Z3333,Z3333⟩⟩,⟨⟨Z930,(R Z5085 u124 124),Z930,Z930⟩,⟨(R u106 Z1752 106),Z6716,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2498,(R Z7143 u95 95),Z2498,Z2498⟩,⟨Z3582,Z7676,Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,Z7685,(R u1 Z9 1)⟩,⟨Z948,(R Z5111 u120 120),Z948,Z948⟩,⟨Z1773,Z6724,Z1773,Z1773⟩,⟨(R Z2505 u128 128),Z7161,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u68 Z171 68),Z3835,Z7812,(R u68 Z171 68)⟩,⟨Z1122,(R Z5366 u103 103),Z1122,Z1122⟩,⟨Z1974,(R Z6839 u95 95),Z1974,Z1974⟩,⟨(R u117 Z2747 117),Z7255,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4352 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1302,(R (R Z5578 u115 115) u124 124),Z1302,Z1302⟩,⟨(R u106 Z2186 106),Z6939,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2950 57),(R (R Z7368 u13 13) u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z667,(R Z4728 u124 124),Z667,Z667⟩,⟨(R (R Z1473 u13 13) u61 61),(R Z5840 u124 124),(R (R Z1473 u13 13) u61 61),(R (R Z1473 u13 13) u61 61)⟩,⟨Z2352,Z7047,Z2352,Z2352⟩,⟨Z3351,(R Z7522 u95 95),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3675,Z7716,(R u65 Z27 65)⟩,⟨(R u4 Z989 4),Z5182,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),Z6744,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2601,(R Z7184 u13 13),Z2601,Z2601⟩⟩,⟨⟨Z242,Z3879,Z7849,Z242⟩,⟨Z1152,(R (R Z5409 u115 115) u124 124),Z1152,Z1152⟩,⟨Z2034,Z6872,Z2034,Z2034⟩,⟨(R u117 Z2785 117),Z7283,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4500 u120 120),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1335,(R Z5690 u124 124),Z1335,Z1335⟩,⟨Z2222,Z6969,Z2222,Z2222⟩,⟨(R u57 Z3015 57),Z7404,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4795 u78 78) u120 120),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1517,Z6085,Z1517,Z1517⟩,⟨Z2403,Z7070,Z2403,Z2403⟩,⟨Z3420,(R Z7579 u95 95),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3727,(R Z7739 u95 95),Z88⟩,⟨(R u53 Z1038 53),(R Z5232 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1874 53),(R Z6773 u13 13),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2671,Z7212,Z2671,Z2671⟩⟩,⟨⟨Z291,Z4122,Z291,Z291⟩,⟨Z1185,Z5474,Z1185,Z1185⟩,⟨(R (R Z2081 u103 103) u120 120),Z6897,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u64 Z2874 64),(R Z7305 u13 13),(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z546,(R Z4612 u124 124),Z546,Z546⟩,⟨Z1369,(R Z5731 u103 103),Z1369,Z1369⟩,⟨(R Z2263 u42 42),Z6996,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u64 (R u62 Z3173 62) 64),(R Z7444 u95 95),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4846 u78 78) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u15 Z1570 15),(R Z6281 u13 13),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2430,(R Z7098 u95 95),Z2430,Z2430⟩,⟨Z3491,Z7625,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3780,(R Z7779 u95 95),(R u4 Z154 4)⟩,⟨Z1090,(R (R Z5304 u115 115) u124 124),Z1090,Z1090⟩,⟨Z1945,Z6808,Z1945,Z1945⟩,⟨(R u53 Z2725 53),Z7236,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4238 u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1239 57),(R Z5521 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2164 106),(R Z6917 u13 13),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2930 121),(R Z7349 u13 13),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4679 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1417 u32 32),(R Z5799 u124 124),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R (R Z2319 u13 13) u61 61),Z7019,(R (R Z2319 u13 13) u61 61),(R (R Z2319 u13 13) u61 61)⟩,⟨(R u64 Z3270 64),Z7479,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z899,(R (R Z4889 u78 78) u115 115),Z899,Z899⟩,⟨(R u65 Z1700 65),(R Z6536 u95 95),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2473 64),(R Z7128 u95 95),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3547,(R Z7653 u95 95),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3595,Z7693,(R u1 Z13 1)⟩,⟨(R Z967 u115 115),(R (R Z5144 u103 103) u120 120),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R Z1813 u103 103),Z6728,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7167,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3841,Z7824,(R u1 Z176 1)⟩,⟨Z1126,(R Z5387 u124 124),Z1126,Z1126⟩,⟨Z1984,Z6846,Z1984,Z1984⟩,⟨(R u117 Z2751 117),(R Z7260 u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4356 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1311,(R Z5654 u103 103),Z1311,Z1311⟩,⟨Z2193,Z6943,Z2193,Z2193⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7379 u13 13),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z671,(R Z4759 u78 78),Z671,Z671⟩,⟨(R Z1495 u95 95),(R Z5849 u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u62 Z2362 62),Z7051,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3357,(R Z7536 u95 95),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3683,Z7723,(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R Z5191 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),Z6754,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2608,Z7190,Z2608,Z2608⟩⟩,⟨⟨Z251,Z3883,Z251,Z251⟩,⟨Z1158,(R Z5416 u124 124),Z1158,Z1158⟩,⟨Z2039,Z6879,Z2039,Z2039⟩,⟨Z2806,Z7290,Z2806,Z2806⟩⟩,⟨⟨Z493,(R Z4528 u103 103),Z493,Z493⟩,⟨Z1339,(R (R Z5698 u115 115) u120 120),Z1339,Z1339⟩,⟨Z2228,Z6976,Z2228,Z2228⟩,⟨(R (R Z3050 u115 115) u124 124),Z7419,(R (R Z3050 u115 115) u124 124),(R (R Z3050 u115 115) u124 124)⟩⟩,⟨⟨(R u15 (R Z729 u13 13) 15),(R (R Z4809 u78 78) u120 120),(R u15 (R Z729 u13 13) 15),(R u15 (R Z729 u13 13) 15)⟩,⟨(R Z1521 u32 32),Z6190,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u15 Z2410 15),Z7075,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3428,Z7586,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3733,Z7755,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5264 u103 103) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1887 53),(R Z6777 u13 13),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2677,(R Z7218 u95 95),Z2677,Z2677⟩⟩,⟨⟨(R Z328 u79 79),(R Z4148 u103 103),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1203 u32 32),(R Z5484 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2097 57),Z6903,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u64 Z2879 64),(R (R Z7323 u13 13) u95 95),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4636 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1377,(R (R Z5739 u103 103) u120 120),Z1377,Z1377⟩,⟨Z2267,(R Z7001 u95 95),Z2267,Z2267⟩,⟨(R u64 Z3221 64),Z7451,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4856 u78 78) u103 103) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1644 96),Z6350,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2449 u79 79) u103 103),Z7112,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3505,Z7637,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3789,(R Z7785 u95 95),(R u4 Z158 4)⟩,⟨Z1100,(R Z5323 u120 120),Z1100,Z1100⟩,⟨Z1959,Z6823,Z1959,Z1959⟩,⟨(R u53 Z2732 53),Z7242,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4250,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R Z5535 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2173 106),(R (R Z6923 u13 13) u95 95),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2935 121),(R Z7354 u13 13),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z644,(R (R Z4698 u115 115) u124 124),Z644,Z644⟩,⟨(R u96 Z1425 96),(R Z5813 u120 120),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2325,Z7025,Z2325,Z2325⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7491,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z911,(R (R (R Z4898 u78 78) u120 120) u124 124),Z911,Z911⟩,⟨Z1735,Z6646,Z1735,Z1735⟩,⟨Z2484,Z7134,Z2484,Z2484⟩,⟨Z3568,(R Z7658 u95 95),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R Z7700 u95 95),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R Z5160 u115 115),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1817 u103 103) u115 115),Z6736,(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,⟨Z2560,(R Z7175 u13 13),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z208 65),Z3866,Z7833,(R u65 Z208 65)⟩,⟨Z1134,(R Z5399 u120 120),Z1134,Z1134⟩,⟨Z1996,(R Z6854 u95 95),Z1996,Z1996⟩,⟨(R u62 (R u53 Z2755 53) 62),Z7268,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4366,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1320,(R Z5662 u103 103),Z1320,Z1320⟩,⟨Z2207,Z6952,Z2207,Z2207⟩,⟨(R u57 Z3001 57),(R Z7386 u13 13),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4764 u78 78) u120 120),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1499 u95 95),(R (R Z5857 u120 120) u124 124),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2370 u42 42),(R Z7057 u13 13),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3376,Z7564,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3694,Z7728,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5205 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),Z6760,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2623,Z7196,Z2623,Z2623⟩⟩,⟨⟨(R Z275 u78 78),Z3889,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1174,(R Z5450 u120 120),Z1174,Z1174⟩,⟨Z2055,Z6886,Z2055,Z2055⟩,⟨(R u53 Z2817 53),(R Z7297 u13 13),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z517,(R (R Z4542 u103 103) u124 124),Z517,Z517⟩,⟨Z1347,(R Z5706 u124 124),Z1347,Z1347⟩,⟨Z2237,Z6982,Z2237,Z2237⟩,⟨Z3072,Z7428,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z760 15),(R Z4819 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u96 Z1537 96),Z6226,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2415,Z7079,Z2415,Z2415⟩,⟨Z3462,(R Z7598 u95 95),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3739,Z7760,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5281 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),(R Z6784 u95 95),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R Z2714 u115 115) u120 120) u124 124),Z7224,(R (R (R Z2714 u115 115) u120 120) u124 124),(R (R (R Z2714 u115 115) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4179 u124 124),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R Z1208 u32 32),Z5493,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6907,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2918 57),(R (R Z7334 u13 13) u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4660 u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1391,(R (R (R Z5747 u103 103) u120 120) u124 124),Z1391,Z1391⟩,⟨Z2273,(R Z7006 u95 95),Z2273,Z2273⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z7457 u95 95),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z879,(R (R Z4873 u78 78) u124 124),Z879,Z879⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6394,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2459,Z7116,Z2459,Z2459⟩,⟨Z3536,(R Z7643 u95 95),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3803,(R Z7791 u95 95),(R u68 Z163 68)⟩,⟨Z1105,(R Z5336 u120 120),Z1105,Z1105⟩,⟨Z1964,Z6827,Z1964,Z1964⟩,⟨(R u117 Z2738 117),Z7246,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4303 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1276 121),(R Z5556 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2177 106),(R Z6927 u13 13),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2940 121),(R Z7358 u13 13),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4712 u120 120) u124 124),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R Z1444 u124 124),(R Z5825 u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2336,Z7034,Z2336,Z2336⟩,⟨Z3319,(R Z7503 u95 95),Z3319,Z3319⟩⟩,⟨⟨Z916,(R Z5069 u120 120),Z916,Z916⟩,⟨(R u106 Z1746 106),Z6713,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2491,(R Z7140 u95 95),Z2491,Z2491⟩,⟨Z3578,Z7671,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,Z7712,(R u65 Z23 65)⟩,⟨(R u4 Z982 4),(R Z5169 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),Z6740,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2585,(R Z7180 u13 13),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z218 65),Z3875,Z7838,(R u65 Z218 65)⟩,⟨Z1141,(R Z5404 u120 120),Z1141,Z1141⟩,⟨Z2003,Z6867,Z2003,Z2003⟩,⟨(R u53 Z2760 53),Z7275,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z452,(R Z4472 u103 103),Z452,Z452⟩,⟨Z1328,(R Z5683 u120 120),Z1328,Z1328⟩,⟨Z2215,(R Z6962 u95 95),Z2215,Z2215⟩,⟨(R u57 Z3011 57),(R Z7392 u13 13),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4780 u78 78) u120 120),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u62 Z1507 62),(R (R Z5865 u115 115) u120 120),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u106 Z2385 106),(R Z7063 u13 13),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3412,Z7574,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3721,(R Z7735 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1018,(R Z5218 u120 120),Z1018,Z1018⟩,⟨(R u68 Z1863 68),(R Z6767 u13 13),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2639,Z7200,Z2639,Z2639⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4035 u78 78) u120 120),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1179 u95 95),(R Z5457 u103 103),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6891,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u53 Z2821 53),(R Z7301 u13 13),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z541 u79 79),Z4596,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1364,(R (R Z5722 u103 103) u124 124),Z1364,Z1364⟩,⟨Z2241,Z6989,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7437,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4838 u78 78) u103 103),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1566,(R Z6269 u13 13),Z1566,Z1566⟩,⟨(R u15 Z2419 15),Z7089,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3470,(R Z7602 u95 95),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3763,Z7766,(R u4 Z146 4)⟩,⟨Z1070,(R Z5294 u120 120),Z1070,Z1070⟩,⟨Z1937,Z6789,Z1937,Z1937⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7229 u95 95),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z340 4),Z4220,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1219 96),(R (R Z5500 u115 115) u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2125 121),Z6912,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2926 57),(R Z7341 u13 13),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4664 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1397,(R Z5793 u124 124),Z1397,Z1397⟩,⟨(R Z2293 u124 124),Z7012,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7474,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z888,(R (R Z4880 u78 78) u124 124),Z888,Z888⟩,⟨(R u1 Z1663 1),Z6470,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2468 64),Z7123,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3542,Z7647,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3809,Z7803,(R u68 Z167 68)⟩,⟨Z1116,Z5356,Z1116,Z1116⟩,⟨Z1970,Z6834,Z1970,Z1970⟩,⟨(R u117 Z2742 117),Z7251,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4314,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1288,(R Z5569 u124 124),Z1288,Z1288⟩,⟨(R u106 Z2182 106),Z6932,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2945 121),(R (R Z7364 u13 13) u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z663,(R Z4720 u120 120),Z663,Z663⟩,⟨(R Z1469 u61 61),(R Z5834 u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2346,Z7040,Z2346,Z2346⟩,⟨Z3335,(R Z7513 u95 95),Z3335,Z3335⟩⟩,⟨⟨Z935,Z5087,Z935,Z935⟩,⟨(R u106 Z1755 106),Z6717,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2501 u128 128),Z7154,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3583,Z7678,Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3591,(R Z7688 u95 95),(R u1 Z10 1)⟩,⟨Z954,(R Z5112 u124 124),Z954,Z954⟩,⟨Z1782,Z6725,Z1782,Z1782⟩,⟨(R Z2506 u128 128),Z7163,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u68 Z172 68),Z3837,Z7819,(R u68 Z172 68)⟩,⟨Z1123,(R (R Z5369 u103 103) u120 120),Z1123,Z1123⟩,⟨Z1975,Z6843,Z1975,Z1975⟩,⟨(R u117 Z2748 117),(R Z7257 u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4353 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1305,(R (R Z5581 u120 120) u124 124),Z1305,Z1305⟩,⟨(R u106 Z2187 106),Z6940,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z7373 u13 13),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z668,(R Z4752 u78 78),Z668,Z668⟩,⟨Z1479,(R (R Z5843 u115 115) u120 120),Z1479,Z1479⟩,⟨(R u62 Z2356 62),Z7048,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3352,Z7525,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3677,Z7719,(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R Z5186 u115 115),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),Z6745,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2602,(R Z7185 u13 13),Z2602,Z2602⟩⟩,⟨⟨Z248,Z3880,Z248,Z248⟩,⟨Z1153,(R Z5411 u115 115),Z1153,Z1153⟩,⟨Z2035,Z6874,Z2035,Z2035⟩,⟨(R u117 Z2786 117),Z7285,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4504 u124 124),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1336,(R Z5693 u115 115),Z1336,Z1336⟩,⟨Z2223,Z6971,Z2223,Z2223⟩,⟨(R u121 Z3037 121),Z7407,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4796 u78 78) u124 124),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u62 Z1518 62),Z6094,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u15 Z2405 15),Z7071,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3422,Z7581,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3729,Z7749,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),Z5234,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1879 53),(R Z6774 u13 13),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2672,Z7215,Z2672,Z2672⟩⟩,⟨⟨Z297,Z4131,Z297,Z297⟩,⟨Z1186,(R Z5476 u115 115),Z1186,Z1186⟩,⟨(R Z2082 u120 120),Z6898,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u64 Z2876 64),(R Z7310 u13 13),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4620,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1370,(R (R Z5733 u103 103) u115 115),Z1370,Z1370⟩,⟨(R Z2264 u42 42),Z6997,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u64 (R u62 Z3174 62) 64),Z7446,(R u64 (R u62 Z3174 62) 64),(R u64 (R u62 Z3174 62) 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4850 u78 78) u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u15 Z1572 15),(R Z6284 u13 13),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2433,Z7103,Z2433,Z2433⟩,⟨Z3493,Z7633,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3784,(R Z7780 u95 95),(R u4 Z155 4)⟩,⟨Z1093,(R (R Z5307 u120 120) u124 124),Z1093,Z1093⟩,⟨Z1948,Z6814,Z1948,Z1948⟩,⟨(R u53 Z2728 53),Z7238,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4240 u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1242 57),Z5525,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2166 106),(R Z6919 u13 13),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2932 121),(R Z7350 u13 13),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4682 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1419 u32 32),(R (R Z5807 u115 115) u120 120),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2320 u13 13) u61 61),Z7020,(R (R Z2320 u13 13) u61 61),(R (R Z2320 u13 13) u61 61)⟩,⟨(R u64 Z3272 64),Z7481,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z901,(R (R Z4891 u78 78) u124 124),Z901,Z901⟩,⟨Z1706,Z6562,Z1706,Z1706⟩,⟨(R u64 Z2474 64),Z7131,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3548,(R Z7654 u95 95),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3596,Z7694,(R u1 Z14 1)⟩,⟨(R Z968 u115 115),(R (R Z5145 u103 103) u124 124),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R (R Z1814 u103 103) u115 115),(R Z6732 u13 13),(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7168,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3854,Z7825,(R u65 Z202 65)⟩,⟨Z1127,(R Z5393 u120 120),Z1127,Z1127⟩,⟨Z1986,(R Z6850 u95 95),Z1986,Z1986⟩,⟨(R u117 Z2752 117),(R Z7261 u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4357 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1313,(R Z5655 u103 103),Z1313,Z1313⟩,⟨Z2194,Z6944,Z2194,Z2194⟩,⟨(R u121 Z2981 121),(R Z7380 u13 13),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z672,(R Z4760 u78 78),Z672,Z672⟩,⟨(R Z1496 u95 95),(R Z5851 u124 124),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2363,(R Z7053 u13 13),Z2363,Z2363⟩,⟨Z3359,(R Z7537 u95 95),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,Z7724,(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z5194,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),(R Z6755 u95 95),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2609,Z7192,Z2609,Z2609⟩⟩,⟨⟨Z254,Z3884,Z254,Z254⟩,⟨Z1161,Z5424,Z1161,Z1161⟩,⟨Z2040,Z6881,Z2040,Z2040⟩,⟨(R u53 Z2807 53),(R Z7294 u13 13),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4536 u103 103) u115 115),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1340,(R (R Z5699 u115 115) u124 124),Z1340,Z1340⟩,⟨Z2233,Z6978,Z2233,Z2233⟩,⟨(R u64 Z3069 64),Z7424,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u15 (R Z731 u13 13) 15),(R (R Z4810 u78 78) u124 124),(R u15 (R Z731 u13 13) 15),(R u15 (R Z731 u13 13) 15)⟩,⟨(R u96 Z1527 96),Z6220,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2412,Z7076,Z2412,Z2412⟩,⟨Z3430,(R Z7588 u95 95),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3735,Z7756,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5265 u103 103) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),Z6781,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2678,Z7221,Z2678,Z2678⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4167,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1204 u32 32),(R Z5485 u124 124),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u57 Z2099 57),Z6904,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2914 57),(R Z7328 u13 13),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4640 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1388 u95 95),(R (R Z5740 u103 103) u124 124),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2268 u42 42),(R Z7002 u95 95),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3237 u61 61),(R Z7453 u95 95),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z859,(R (R Z4858 u78 78) u103 103),Z859,Z859⟩,⟨(R u96 Z1646 96),Z6358,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2451 u79 79) u103 103),Z7113,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3527,Z7638,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3791,(R Z7787 u95 95),(R u68 Z160 68)⟩,⟨Z1101,(R Z5324 u124 124),Z1101,Z1101⟩,⟨Z1961,Z6824,Z1961,Z1961⟩,⟨(R u53 Z2735 53),Z7243,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4298 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),(R (R Z5538 u103 103) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2174 106),(R Z6924 u13 13),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2936 121),(R Z7355 u13 13),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z645,(R (R Z4709 u120 120) u124 124),Z645,Z645⟩,⟨(R u96 Z1426 96),(R Z5815 u124 124),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2328,Z7027,Z2328,Z2328⟩,⟨(R u64 Z3281 64),Z7499,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z913,(R (R Z4900 u78 78) u120 120),Z913,Z913⟩,⟨(R Z1736 u42 42),Z6666,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2485,Z7135,Z2485,Z2485⟩,⟨Z3574,Z7665,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7701 u95 95),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R Z5161 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,Z6737,Z1818,Z1818⟩,⟨Z2576,(R Z7176 u13 13),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z212 65),Z3868,Z7834,(R u65 Z212 65)⟩,⟨Z1135,(R Z5400 u124 124),Z1135,Z1135⟩,⟨Z1998,Z6860,Z1998,Z1998⟩,⟨(R u53 Z2756 53),Z7269,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4388,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,(R Z5676 u120 120),Z1322,Z1322⟩,⟨Z2210,Z6953,Z2210,Z2210⟩,⟨(R u57 Z3002 57),(R Z7388 u13 13),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4765 u78 78) u124 124),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1500,(R Z5859 u120 120),Z1500,Z1500⟩,⟨(R u106 Z2375 106),(R Z7058 u13 13),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3378,Z7567,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3696,Z7730,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),Z5207,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),Z6761,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2634,Z7197,Z2634,Z2634⟩⟩,⟨⟨(R Z276 u78 78),Z3891,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1176 u95 95),(R Z5451 u124 124),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2056,Z6888,Z2056,Z2056⟩,⟨(R u53 Z2818 53),(R (R Z7298 u13 13) u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z529,(R (R Z4544 u103 103) u124 124),Z529,Z529⟩,⟨Z1349,(R Z5717 u103 103),Z1349,Z1349⟩,⟨Z2238,(R Z6983 u95 95),Z2238,Z2238⟩,⟨Z3076,Z7430,Z3076,Z3076⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4822 u78 78) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z6236 u13 13),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u15 Z2416 15),Z7080,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3464,(R Z7599 u95 95),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3741,Z7761,(R u4 Z143 4)⟩,⟨(R u117 Z1065 117),(R Z5282 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1917 117),Z6786,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R Z2715 u115 115) u120 120),Z7225,(R (R Z2715 u115 115) u120 120),(R (R Z2715 u115 115) u120 120)⟩⟩,⟨⟨Z334,Z4187,Z334,Z334⟩,⟨(R u96 Z1210 96),(R Z5495 u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6908 u95 95),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2920 57),(R Z7337 u13 13),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4661 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1392 u95 95),(R (R Z5749 u103 103) u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2275,(R Z7007 u95 95),Z2275,Z2275⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z7458 u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z882,(R Z4875 u78 78),Z882,Z882⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z6442,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u64 Z2460 64),Z7118,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3538,Z7644,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3805,(R Z7792 u95 95),(R u68 Z164 68)⟩,⟨Z1108,(R Z5337 u124 124),Z1108,Z1108⟩,⟨Z1965,Z6829,Z1965,Z1965⟩,⟨(R u117 Z2739 117),(R Z7248 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4304 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1277 121),(R Z5562 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2178 106),(R Z6928 u13 13),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2942 121),(R Z7359 u13 13),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4717 u120 120),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1447,(R (R Z5828 u115 115) u120 120),Z1447,Z1447⟩,⟨Z2342,(R Z7037 u13 13),Z2342,Z2342⟩,⟨Z3320,Z7506,Z3320,Z3320⟩⟩,⟨⟨Z917,Z5074,Z917,Z917⟩,⟨(R u106 Z1749 106),Z6714,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2493,(R Z7141 u95 95),Z2493,Z2493⟩,⟨Z3579,Z7674,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,Z7713,(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R Z5174 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),Z6741,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2598,(R Z7181 u13 13),Z2598,Z2598⟩⟩,⟨⟨(R u65 Z219 65),Z3876,Z7840,(R u65 Z219 65)⟩,⟨Z1146,(R Z5405 u124 124),Z1146,Z1146⟩,⟨Z2030,Z6869,Z2030,Z2030⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7279,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨Z461,Z4480,Z461,Z461⟩,⟨Z1329,(R Z5684 u124 124),Z1329,Z1329⟩,⟨Z2216,Z6964,Z2216,Z2216⟩,⟨(R u57 Z3012 57),(R Z7393 u13 13),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4781 u78 78) u124 124),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1508,(R (R Z5867 u115 115) u124 124),Z1508,Z1508⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z7064 u13 13),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨Z3413,Z7575,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3722,(R Z7736 u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,(R Z5219 u124 124),Z1023,Z1023⟩,⟨(R u68 Z1864 68),(R Z6768 u13 13),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2666,Z7205,Z2666,Z2666⟩⟩,⟨⟨Z281,(R (R Z4036 u78 78) u120 120),Z281,Z281⟩,⟨(R Z1180 u95 95),(R (R Z5460 u103 103) u120 120),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2078 u103 103),(R Z6892 u95 95),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2822 53),(R Z7302 u13 13),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z543,(R Z4604 u115 115),Z543,Z543⟩,⟨Z1365,(R Z5724 u103 103),Z1365,Z1365⟩,⟨Z2242,Z6990,Z2242,Z2242⟩,⟨(R u64 (R u62 Z3170 62) 64),Z7439,(R u64 (R u62 Z3170 62) 64),(R u64 (R u62 Z3170 62) 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4841 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u15 Z1567 15),(R Z6272 u13 13),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2420 15),Z7090,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3471,(R Z7603 u95 95),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3775,(R Z7772 u95 95),(R u4 Z147 4)⟩,⟨Z1076,(R Z5295 u124 124),Z1076,Z1076⟩,⟨Z1939,Z6790,Z1939,Z1939⟩,⟨(R u53 Z2721 53),Z7232,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4228,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1222 96),(R (R Z5503 u120 120) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2126 121),Z6913,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2927 57),(R Z7343 u13 13),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4672,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1398,Z5795,Z1398,Z1398⟩,⟨Z2295,Z7013,Z2295,Z2295⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7475,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z890,(R Z4882 u78 78),Z890,Z890⟩,⟨(R u65 Z1689 65),Z6486,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2470 64),Z7124,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3543,Z7648,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3823,Z7805,(R u68 Z168 68)⟩,⟨Z1119,(R Z5359 u120 120),Z1119,Z1119⟩,⟨Z1971,Z6835,Z1971,Z1971⟩,⟨(R u117 Z2743 117),Z7252,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4328 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1296,Z5571,Z1296,Z1296⟩,⟨(R u106 Z2183 106),Z6934,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2946,(R (R Z7365 u13 13) u95 95),Z2946,Z2946⟩⟩,⟨⟨Z664,(R Z4725 u124 124),Z664,Z664⟩,⟨(R (R Z1470 u13 13) u61 61),(R Z5836 u124 124),(R (R Z1470 u13 13) u61 61),(R (R Z1470 u13 13) u61 61)⟩,⟨Z2347,Z7042,Z2347,Z2347⟩,⟨Z3337,Z7516,Z3337,Z3337⟩⟩,⟨⟨Z938,Z5093,Z938,Z938⟩,⟨Z1761,Z6719,Z1761,Z1761⟩,⟨Z2502,Z7156,Z2502,Z2502⟩,⟨Z3585,Z7680,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3593,Z7691,(R u1 Z11 1)⟩,⟨Z964,(R Z5134 u120 120),Z964,Z964⟩,⟨Z1787,Z6726,Z1787,Z1787⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7164,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3839,Z7821,(R u68 Z173 68)⟩,⟨Z1124,(R (R Z5370 u103 103) u124 124),Z1124,Z1124⟩,⟨Z1976,Z6844,Z1976,Z1976⟩,⟨(R u117 Z2749 117),(R Z7258 u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4354 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1308,(R Z5583 u120 120),Z1308,Z1308⟩,⟨(R u106 Z2188 106),Z6941,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z7374 u13 13),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z669,(R Z4754 u78 78),Z669,Z669⟩,⟨Z1481,(R (R Z5844 u115 115) u124 124),Z1481,Z1481⟩,⟨Z2357,Z7049,Z2357,Z2357⟩,⟨Z3353,Z7528,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,Z7720,(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R (R Z5187 u120 120) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),Z6746,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2605,(R Z7186 u13 13),Z2605,Z2605⟩⟩,⟨⟨Z249,Z3881,Z249,Z249⟩,⟨Z1155,(R (R Z5412 u120 120) u124 124),Z1155,Z1155⟩,⟨Z2036,Z6875,Z2036,Z2036⟩,⟨(R u117 Z2789 117),Z7287,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4520 u103 103),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1337,(R Z5694 u120 120),Z1337,Z1337⟩,⟨Z2224,Z6972,Z2224,Z2224⟩,⟨(R u121 Z3038 121),Z7408,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 (R Z727 u13 13) 15),(R Z4798 u78 78),(R u15 (R Z727 u13 13) 15),(R u15 (R Z727 u13 13) 15)⟩,⟨(R u62 Z1519 62),Z6162,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2406,Z7072,Z2406,Z2406⟩,⟨Z3424,Z7582,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3730,Z7750,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5254 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1883 53),(R Z6775 u13 13),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2673,Z7216,Z2673,Z2673⟩⟩,⟨⟨(R u15 Z301 15),Z4134,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1189,(R Z5477 u120 120),Z1189,Z1189⟩,⟨Z2083,Z6899,Z2083,Z2083⟩,⟨(R u64 Z2877 64),(R Z7316 u13 13),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4632 u115 115),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1375,(R (R Z5734 u103 103) u120 120),Z1375,Z1375⟩,⟨(R Z2265 u42 42),Z6998,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7449,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4851 u78 78) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u15 Z1573 15),(R Z6286 u13 13),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2439,Z7108,Z2439,Z2439⟩,⟨Z3495,(R Z7634 u95 95),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3786,(R Z7783 u95 95),(R u4 Z156 4)⟩,⟨Z1097,(R Z5309 u120 120),Z1097,Z1097⟩,⟨Z1949,Z6816,Z1949,Z1949⟩,⟨(R u53 Z2729 53),(R Z7239 u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4242 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1248 57),(R Z5528 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2167 106),(R Z6920 u13 13),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2933 121),(R Z7351 u13 13),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4694 u115 115) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1420 u32 32),(R (R Z5808 u115 115) u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2321 u13 13) u61 61),Z7023,(R (R Z2321 u13 13) u61 61),(R (R Z2321 u13 13) u61 61)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7483,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z905,(R (R (R Z4894 u78 78) u115 115) u120 120),Z905,Z905⟩,⟨Z1712,(R Z6594 u95 95),Z1712,Z1712⟩,⟨Z2481,Z7132,Z2481,Z2481⟩,⟨Z3550,(R Z7656 u95 95),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3603,Z7695,(R u1 Z15 1)⟩,⟨(R Z969 u115 115),Z5157,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z1815 u115 115),Z6733,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7170,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3860,Z7827,(R u65 Z206 65)⟩,⟨Z1128,(R Z5394 u124 124),Z1128,Z1128⟩,⟨Z1990,(R Z6852 u95 95),Z1990,Z1990⟩,⟨Z2753,(R Z7262 u95 95),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z427 65),(R Z4358 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1314,(R (R Z5659 u103 103) u120 120),Z1314,Z1314⟩,⟨Z2196,Z6949,Z2196,Z2196⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7384 u13 13),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z675 u13 13),(R Z4761 u78 78),(R Z675 u13 13),(R Z675 u13 13)⟩,⟨(R Z1497 u95 95),(R (R Z5853 u115 115) u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u62 Z2364 62),(R Z7055 u13 13),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3373,Z7550,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3686,Z7725,(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z5201,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),Z6757,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2610,(R Z7193 u95 95),Z2610,Z2610⟩⟩,⟨⟨Z264,Z3885,Z264,Z264⟩,⟨Z1165,(R Z5428 u124 124),Z1165,Z1165⟩,⟨Z2044,Z6884,Z2044,Z2044⟩,⟨(R u53 Z2809 53),(R Z7295 u13 13),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z506 15),(R (R Z4538 u103 103) u120 120),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1341,(R (R Z5702 u120 120) u124 124),Z1341,Z1341⟩,⟨Z2234,Z6979,Z2234,Z2234⟩,⟨(R u64 Z3070 64),(R Z7425 u95 95),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z758,(R Z4812 u78 78),Z758,Z758⟩,⟨(R u96 Z1528 96),Z6222,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2413,Z7077,Z2413,Z2413⟩,⟨Z3456,Z7593,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3737,Z7757,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5267 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1905 117),Z6782,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2679,Z7222,Z2679,Z2679⟩⟩,⟨⟨(R Z330 u103 103),(R Z4171 u115 115),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R Z1206 u32 32),(R Z5490 u120 120),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6905,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2916 57),(R Z7330 u13 13),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4656 u115 115),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1389 u95 95),(R (R (R Z5743 u103 103) u115 115) u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u106 Z2269 106),(R Z7003 u95 95),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3254,(R Z7454 u95 95),Z3254,Z3254⟩⟩,⟨⟨Z864,(R Z4868 u78 78),Z864,Z864⟩,⟨(R u96 Z1649 96),Z6362,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2453 u79 79) u103 103),Z7114,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3530,Z7639,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3792,(R Z7788 u95 95),(R u68 Z161 68)⟩,⟨Z1102,(R Z5329 u103 103),Z1102,Z1102⟩,⟨Z1962,Z6825,Z1962,Z1962⟩,⟨(R (R u53 Z2736 53) u61 61),Z7244,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4301 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),(R (R Z5539 u103 103) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2175 106),(R Z6925 u13 13),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2937 121),(R Z7356 u13 13),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4710 u120 120) u124 124),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1431 96),(R Z5819 u120 120),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2330,Z7028,Z2330,Z2330⟩,⟨(R u64 (R Z3289 u32 32) 64),Z7501,(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨Z914,(R (R Z4902 u78 78) u124 124),Z914,Z914⟩,⟨(R Z1738 u42 42),Z6682,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2487,(R Z7138 u95 95),Z2487,Z2487⟩,⟨Z3575,Z7667,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7702 u95 95),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),(R Z5162 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),Z6738,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2581,(R Z7178 u13 13),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z213 65),Z3873,Z7835,(R u65 Z213 65)⟩,⟨Z1137,Z5402,Z1137,Z1137⟩,⟨Z2001,Z6864,Z2001,Z2001⟩,⟨(R u53 Z2757 53),Z7272,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z436,(R Z4406 u120 120),Z436,Z436⟩,⟨Z1325,(R Z5677 u124 124),Z1325,Z1325⟩,⟨Z2212,Z6957,Z2212,Z2212⟩,⟨(R u57 Z3003 57),(R Z7389 u13 13),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4767 u78 78),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1505,(R Z5861 u124 124),Z1505,Z1505⟩,⟨Z2376,(R (R Z7059 u13 13) u95 95),Z2376,Z2376⟩,⟨Z3382,Z7568,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3718,(R Z7733 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),Z5208,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),(R Z6764 u13 13),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2635,Z7198,Z2635,Z2635⟩⟩,⟨⟨Z277,(R Z3978 u78 78),Z277,Z277⟩,⟨(R Z1177 u95 95),Z5453,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2067,Z6889,Z2067,Z2067⟩,⟨(R u53 Z2819 53),(R Z7299 u13 13),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z535,(R Z4552 u103 103),Z535,Z535⟩,⟨Z1358,(R (R Z5720 u103 103) u115 115),Z1358,Z1358⟩,⟨Z2239,Z6985,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7431,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4823 u78 78) u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1564,(R Z6252 u13 13),Z1564,Z1564⟩,⟨(R u15 Z2417 15),(R Z7086 u95 95),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3465,(R Z7600 u95 95),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3746,Z7763,(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),(R Z5288 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,Z6787,Z1924,Z1924⟩,⟨(R (R Z2716 u115 115) u124 124),Z7227,(R (R Z2716 u115 115) u124 124),(R (R Z2716 u115 115) u124 124)⟩⟩,⟨⟨(R u4 Z335 4),Z4198,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1213 96),(R Z5496 u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2121 121),Z6910,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),(R Z7339 u13 13),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4662 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1393 u95 95),(R (R Z5751 u103 103) u124 124),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u106 Z2279 106),Z7009,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7459 u95 95),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z885,(R Z4876 u78 78),Z885,Z885⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z6454,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2465,(R Z7119 u95 95),Z2465,Z2465⟩,⟨Z3539,Z7645,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3806,Z7797,(R u68 Z165 68)⟩,⟨Z1110,Z5339,Z1110,Z1110⟩,⟨Z1966,(R Z6830 u95 95),Z1966,Z1966⟩,⟨(R u117 Z2740 117),Z7249,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4310,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),(R Z5563 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2179 106),(R Z6929 u13 13),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2943 121),(R Z7360 u13 13),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4718 u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1452,(R (R Z5829 u115 115) u124 124),Z1452,Z1452⟩,⟨Z2344,Z7038,Z2344,Z2344⟩,⟨Z3331,Z7508,Z3331,Z3331⟩⟩,⟨⟨Z922,(R Z5084 u120 120),Z922,Z922⟩,⟨Z1750,(R Z6715 u13 13),Z1750,Z1750⟩,⟨Z2495,(R Z7142 u95 95),Z2495,Z2495⟩,⟨Z3581,Z7675,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,Z7714,(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R Z5175 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),Z6742,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2599,(R Z7182 u13 13),Z2599,Z2599⟩⟩,⟨⟨Z225,Z3877,Z7844,Z225⟩,⟨Z1148,Z5407,Z1148,Z1148⟩,⟨Z2032,Z6870,Z2032,Z2032⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7280,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4498 u120 120),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1331,Z5686,Z1331,Z1331⟩,⟨Z2220,Z6967,Z2220,Z2220⟩,⟨(R u57 Z3013 57),(R Z7395 u13 13),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4785 u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u62 Z1509 62),(R (R Z5870 u120 120) u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2401,(R Z7065 u13 13),Z2401,Z2401⟩,⟨Z3417,Z7576,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3725,(R Z7737 u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),Z5221,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1865,(R Z6769 u13 13),Z1865,Z1865⟩,⟨Z2667,(R Z7206 u95 95),Z2667,Z2667⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z4040 u78 78) u124 124),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1181 u95 95),(R (R Z5461 u103 103) u124 124),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6895,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u117 Z2847 117),(R Z7303 u13 13),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4606 u120 120),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1366,(R (R Z5728 u103 103) u120 120),Z1366,Z1366⟩,⟨Z2248,(R Z6992 u95 95),Z2248,Z2248⟩,⟨(R u64 (R u62 Z3171 62) 64),Z7440,(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4842 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,(R Z6276 u13 13),Z1568,Z1568⟩,⟨(R u15 Z2421 15),Z7091,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3472,Z7621,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3776,(R Z7776 u95 95),(R u4 Z152 4)⟩,⟨Z1087,(R Z5299 u120 120),Z1087,Z1087⟩,⟨Z1942,Z6791,Z1942,Z1942⟩,⟨(R u53 Z2722 53),Z7234,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4236 u115 115),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1231 u120 120),(R Z5505 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u121 Z2128 121),Z6914,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2928 57),(R (R Z7344 u13 13) u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4674 u115 115),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1415 u32 32),(R Z5797 u115 115),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2316 u61 61),Z7017,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7476,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z895,(R (R Z4885 u78 78) u120 120),Z895,Z895⟩,⟨(R u65 Z1692 65),Z6514,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2471 64),Z7125,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3545,Z7649,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3830,Z7806,(R u68 Z169 68)⟩,⟨Z1120,(R Z5360 u124 124),Z1120,Z1120⟩,⟨Z1972,Z6836,Z1972,Z1972⟩,⟨(R u117 Z2744 117),Z7253,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z384,Z4336,Z384,Z384⟩,⟨Z1299,Z5576,Z1299,Z1299⟩,⟨(R u106 Z2184 106),Z6936,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u62 (R u57 Z2947 57) 62),(R (R Z7366 u13 13) u95 95),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨Z665,(R Z4726 u124 124),Z665,Z665⟩,⟨(R (R Z1471 u13 13) u61 61),(R Z5838 u115 115),(R (R Z1471 u13 13) u61 61),(R (R Z1471 u13 13) u61 61)⟩,⟨Z2348,Z7043,Z2348,Z2348⟩,⟨Z3339,Z7518,Z3339,Z3339⟩⟩,⟨⟨Z941,(R Z5098 u120 120),Z941,Z941⟩,⟨Z1765,Z6721,Z1765,Z1765⟩,⟨(R Z2503 u128 128),Z7158,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3586,Z7682,Z3586,Z3586⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31245 ok31245)
