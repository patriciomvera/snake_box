import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s27793 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 57349) (lf 57349)) (node (lf 89464347826477860678565896) (lf 7822347315643144585246) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8781650092016033906830) (lf 134154579509304) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 1044938479454978096) (lf 16175194319) (lf 16175194319))) (node (node (lf 756688309476966532) (lf 878300894658461736) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16040583345) (lf 927836086473424940) (lf 16040583345) (lf 16040583345)) (node (lf 1777875) (lf 720657313635139596) (lf 1777875) (lf 1777875)) (lf 974951)) (node (node (lf 7748434236364146507923) (lf 1008922877850550356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 1008922871206674496) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709890896033) (lf 93468420816916) (lf 123709890896033) (lf 123709890896033)) (lf 3375377)) (node (node (lf 105014166282391) (lf 9371846792941266337816) (lf 105014166282391) (lf 105014166282391)) (node (lf 125908377215173) (lf 9127485448) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257865) (lf 15570567272) (lf 15638257865) (lf 15638257865)) (lf 3293509))) (node (node (node (lf 1597579) (lf 3473791) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 7822194198753371848744) (lf 1400875) (lf 1400875)) (node (lf 6510223437) (lf 14966833214) (lf 6510223437) (lf 6510223437)) (node (lf 62129722499121) (lf 855787295239290930) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11476787339) (lf 954870334929666092) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 9372080991117006307372) (lf 1450033) (lf 1450033)) (node (lf 6510288981) (lf 90169349013516) (lf 6510288981) (lf 6510288981)) (lf 8389615723)) (node (node (lf 954862087250813074) (lf 1144046259834699888) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362543145) (lf 9371873840927309676616) (lf 4362543145) (lf 4362543145)) (node (lf 1990887) (lf 134150351650836) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 1351843) (lf 9371954879332323426328) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 116011094409236) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 8560081973902582349860) (lf 7181262891) (lf 7181262891)) (lf 3359055))) (node (node (node (lf 10000375941) (lf 1008895936929988632) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 7822320299542938452008) (lf 59926403915789) (lf 59926403915789)) (node (lf 680003) (lf 846753704886501384) (lf 680003) (lf 680003)) (node (lf 1085498367919587504) (lf 12752224318) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11543879812) (lf 13086851136) (lf 11543879812) (lf 11543879812)) (node (lf 1466419) (lf 1080962874132234292) (lf 1466419) (lf 1466419)) (node (lf 680011) (lf 8707745985290935238668) (lf 680011) (lf 680011)) (lf 139105067245757)) (node (node (lf 31337759285257) (lf 9297915701458217795608) (lf 31337759285257) (lf 31337759285257)) (node (lf 16912982188) (lf 1080987063388209228) (lf 16912982188) (lf 16912982188)) (node (lf 7852564517) (lf 936842191719497770) (lf 7852564517) (lf 7852564517)) (lf 3424553)) (node (node (lf 6641602578041397330052) (lf 7379472335485979164702) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8560262138234951729288) (lf 1098994318561935396) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722466349) (lf 104464611000356) (lf 62129722466349) (lf 62129722466349)) (lf 3539291))) (node (node (node (lf 13356032135) (lf 89620801388574) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 8264952087519248678956) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117540287063797563540) (lf 6494001586253917896712) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662549) (lf 8781713156148537688168) (lf 16443662549) (lf 16443662549))) (node (node (lf 5435940877) (lf 113262784528460) (lf 5435940877) (lf 5435940877)) (node (lf 31339638464533) (lf 954873077803057216) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101305045) (lf 855761998687174670) (lf 15101305045) (lf 15101305045)) (lf 140204578824383)) (node (node (lf 972865490711117960) (lf 8264952076524132401176) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1441187619047669808) (lf 9372081013107238862932) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 108203214782563847118569510) (lf 114359947362360) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3178809)) (node (node (lf 31339370061863) (lf 900806791725056030) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928820162573) (lf 14161412144) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598572) (lf 8781505954281794551846) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342697)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121824393) (lf 8855392005370522796062) (lf 97318121824393) (lf 97318121824393)) (node (lf 62127843434573) (lf 116012436914256) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718439) (lf 8560226095687728234544) (lf 17114718439) (lf 17114718439))) (node (node (lf 900812294652502148) (lf 954870334661230632) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16040419495) (lf 1144008871808434220) (lf 16040419495) (lf 16040419495)) (node (lf 1777815) (lf 81373255860236) (lf 1777815) (lf 1777815)) (lf 17114783987)) (node (node (lf 5704458261) (lf 1135023667417153620) (lf 5704458261) (lf 5704458261)) (node (lf 1098977826827436180) (lf 1080987063388209216) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1013431976714764448) (lf 846774596413046804) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490065)) (node (node (lf 8191210140627843104910) (lf 1134990677303197720) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1026930679425286276) (lf 950340894765252622) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241449) (lf 15973220462) (lf 15638241449) (lf 15638241449)) (lf 3424585))) (node (node (node (lf 2483101701) (lf 878288798956634136) (lf 2483101701) (lf 2483101701)) (node (lf 129204227498123) (lf 810740296198815784) (lf 129204227498123) (lf 129204227498123)) (node (lf 7583965257) (lf 1062965524495695952) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488510795824) (lf 134152364916786) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1155085) (lf 1144021519279570988) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 954862082686713908) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288921) (lf 8707628891700623392780) (lf 6510288921) (lf 6510288921)) (lf 16980599027)) (node (node (lf 2080579607) (lf 711652309108768792) (lf 2080579607) (lf 2080579607)) (node (lf 35737953542169) (lf 8855446071655795523656) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925283) (lf 90170691354660) (lf 1925283) (lf 1925283)) (lf 3440927)) (node (node (lf 1351717) (lf 6346436652957855711262) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877768) (lf 116010423418930) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726059) (lf 846774597486788644) (lf 15906726059) (lf 15906726059)) (lf 3539279))) (node (node (node (lf 13221666949) (lf 1135014318682636312) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 1008898681950797864) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728707) (lf 846754804398145544) (lf 1728707) (lf 1728707)) (node (lf 1085497268139327664) (lf 15839232108) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2080497671) (lf 116561319460928) (lf 2080497671) (lf 2080497671)) (node (lf 98968060313746) (lf 9371873829932193398836) (lf 98968060313746) (lf 98968060313746)) (node (lf 1810643) (lf 127552744914956) (lf 1810643) (lf 1810643)) (lf 1139548161054703804)) (node (node (lf 10330573028832560988168) (lf 7379472332187444281368) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592287) (lf 1144046255204073548) (lf 4362592287) (lf 4362592287)) (node (lf 15638241477) (lf 103365905481776) (lf 15638241477) (lf 15638241477)) (lf 3309867)) (node (node (lf 8412526040113556504708) (lf 8855211861385427648542) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302231115) (lf 116011094556710) (lf 5302231115) (lf 5302231115)) (node (lf 110016824868412175078228012) (lf 792724797640802342) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3440993))) (node (node (node (lf 22541666164743) (lf 107212987531294) (lf 22541666164743) (lf 22541666164743)) (node (lf 8707655931444491223180) (lf 927836086473326636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 729171) (lf 96766150443016) (lf 729171) (lf 729171)) (lf 16980549845)) (node (node (lf 3288440841) (lf 131952334995532) (lf 3288440841) (lf 3288440841)) (node (lf 11363446580124630417428) (lf 1144024264971190336) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 778319) (lf 738678309751390228) (lf 778319) (lf 778319)) (lf 1148553160883421374)) (node (node (lf 19059081228) (lf 900803493190172696) (lf 19059081228) (lf 19059081228)) (node (lf 1441187619047669808) (lf 9372081028500401651824) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638257831) (lf 104466222415934) (lf 15638257831) (lf 15638257831)) (lf 3522875)) (node (node (lf 57728185999399) (lf 1008893184392560670) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124497688531337228) (lf 950363986925699122) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129856897103) (lf 8707655929791062081578) (lf 62129856897103) (lf 62129856897103)) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 128104984289445) (lf 9298167906335885885470) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436465225) (lf 134154580099188) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946281) (lf 8707908134668730171440) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033271307) (lf 1008913530189774888) (lf 5033271307) (lf 5033271307)) (node (lf 12819161231) (lf 8265096202707324796972) (lf 12819161231) (lf 12819161231)) (node (lf 1827015) (lf 936836692819181580) (lf 1827015) (lf 1827015)) (lf 135256306680024)) (node (node (lf 83418980840614172431630340) (lf 1135030262339436640) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7986421811) (lf 1144046255204073536) (lf 7986421811) (lf 7986421811)) (node (lf 876647) (lf 1098959680723943444) (lf 876647) (lf 876647)) (lf 3375385)) (node (node (lf 10805821592) (lf 9298086838244058185752) (lf 10805821592) (lf 10805821592)) (node (lf 5302198343) (lf 950363984509779982) (lf 5302198343) (lf 5302198343)) (node (lf 15638012073) (lf 747687701855387684) (lf 15638012073) (lf 15638012073)) (lf 3293515))) (node (node (node (lf 4630618117) (lf 878300893584719896) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 900812289283194920) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353743) (lf 15570985064) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107217) (lf 1540152) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 630797) (lf 927848737702264884) (lf 630797) (lf 630797)) (node (lf 7583703081) (lf 1144013269854847028) (lf 7583703081) (lf 7583703081)) (node (lf 1777877) (lf 96766418878476) (lf 1777877) (lf 1777877)) (lf 1144052860663513322)) (node (node (lf 188423) (lf 9297870665461944008728) (lf 188423) (lf 188423)) (node (lf 4228276267) (lf 954876376337989708) (lf 4228276267) (lf 4228276267)) (node (lf 8929278100447367282850) (lf 1098968479770247204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 88255274414891845003001860) (lf 756691603917439006) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035269) (lf 950350791846445092) (lf 128107132035269) (lf 128107132035269)) (node (lf 15772246187) (lf 855774093315080228) (lf 15772246187) (lf 15772246187)) (lf 3490133))) (node (node (node (lf 2617319431) (lf 756694358199435294) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884139) (lf 8265096200508301541416) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327403610133) (lf 792721504474628104) (lf 64327403610133) (lf 64327403610133)) (node (lf 9224480056519836713138) (lf 129755123646526) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671480971) (lf 131954482479168) (lf 10671480971) (lf 10671480971)) (node (lf 133052920774802) (lf 8855446060660679245876) (lf 133052920774802) (lf 133052920774802)) (node (lf 2056415) (lf 792721504877281294) (lf 2056415) (lf 2056415)) (lf 1139544861982818492)) (node (node (lf 88520954912905) (lf 8264916047727113371672) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956063) (lf 9298113889528636407886) (lf 69823350956063) (lf 69823350956063)) (node (lf 15906676901) (lf 11812470832) (lf 15906676901) (lf 15906676901)) (lf 3211569)) (node (node (lf 11342766215) (lf 7379508364282998194206) (lf 11342766215) (lf 11342766215)) (node (lf 13893197963) (lf 1044951123167608870) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091621) (lf 103365233541158) (lf 139104396091621) (lf 139104396091621)) (lf 3539297))) (node (node (node (lf 4899282953) (lf 1008895937332641822) (lf 4899282953) (lf 4899282953)) (node (lf 11879669927) (lf 1135001672419377196) (lf 11879669927) (lf 11879669927)) (node (lf 680007) (lf 12617580552) (lf 680007) (lf 680007)) (lf 16443416757)) (node (node (lf 1225023080049508360) (lf 139648916504652) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 103915996995733) (lf 131948912148544) (lf 103915996995733) (lf 103915996995733)) (node (lf 1827023) (lf 855771900063236116) (lf 1827023) (lf 1827023)) (lf 3252619)) (node (node (lf 19059081228) (lf 1008889885857677336) (lf 19059081228) (lf 19059081228)) (node (lf 1614019) (lf 950357387037261832) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 936853186835775550) (lf 15503777959) (lf 15503777959)) (lf 3440961)) (node (node (lf 57727649128485) (lf 7822320294045380313118) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465358) (lf 1071972721737187378) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503521126143666995278) (lf 104465013653546) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 1044931881915957412) (lf 9372080983420424912926) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 53331750395977) (lf 1827004) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913457) (lf 134152230699056) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403029131) (lf 94562295316515) (lf 10403029131) (lf 10403029131)) (node (lf 855780697633505422) (lf 9298167914032467279916) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1630359) (lf 6272631652368769122316) (lf 1630359) (lf 1630359)) (lf 16510681304)) (node (node (lf 117110136316053) (lf 1135039060579942512) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512784544570589206) (lf 1008916274136842312) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1990885) (lf 12617678868) (lf 1990885) (lf 1990885)) (lf 3375389)) (node (node (lf 303139) (lf 9298113859841822457880) (lf 303139) (lf 303139)) (node (lf 13490512007) (lf 950350790772703252) (lf 13490512007) (lf 13490512007)) (node (lf 7315742795) (lf 846770199440212004) (lf 7315742795) (lf 7315742795)) (lf 3440973))) (node (node (node (lf 9463472261) (lf 89620398833688) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 1008898681950699560) (lf 59926403964941) (lf 59926403964941)) (node (lf 131956429430990) (lf 1099009165123027054) (lf 131956429430990) (lf 131956429430990)) (node (lf 132507057856721) (lf 13153894456) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9463480452) (lf 1144021519816441908) (lf 9463480452) (lf 9463480452)) (node (lf 16174686381) (lf 9371846808334429126708) (lf 16174686381) (lf 16174686381)) (node (lf 15101272217) (lf 1062952875548573708) (lf 15101272217) (lf 15101272217)) (lf 208915598884972)) (node (node (lf 10671546515) (lf 756688305382555672) (lf 10671546515) (lf 10671546515)) (node (lf 1414197357364789290) (lf 1008922871206674508) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 7852630117) (lf 103365234393126) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 125905692598437) (lf 9297915704756752678942) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035209) (lf 950363985986175012) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727060930661) (lf 1044938478649671716) (lf 68727060930661) (lf 68727060930661)) (lf 3539287))) (node (node (node (lf 11208302727) (lf 810737553727979550) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577765) (lf 9298239969427482083368) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308436063486623764) (lf 6493992579054663139336) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 68727329169461) (lf 8707908152260916215888) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892837519) (lf 139651063988288) (lf 13892837519) (lf 13892837519)) (node (lf 64325255864371) (lf 9372026952319524274228) (lf 64325255864371) (lf 64325255864371)) (node (lf 2056395) (lf 7231871352502177021966) (lf 2056395) (lf 2056395)) (lf 14093884496544365527102)) (node (node (lf 7969714099905612644488) (lf 810731500105793560) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8523341855) (lf 9298167936022699835476) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 936846589766008882) (lf 1892455) (lf 1892455)) (lf 3522869)) (node (node (lf 26940786663461) (lf 8264952079822667284510) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710789) (lf 14161330214) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399416036) (lf 855787294433984550) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3506535))) (node (node (node (lf 92919001325701) (lf 1134996726899245086) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819243175) (lf 8265042159511796252716) (lf 12819243175) (lf 12819243175)) (node (lf 974919) (lf 114358336749576) (lf 974919) (lf 974919)) (lf 9298262528114529304756)) (node (node (lf 3422724115) (lf 1080977173353726030) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 1008919572671742016) (lf 134702322573461) (lf 134702322573461)) (node (lf 1585320401457315920) (lf 738671706507608084) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3350935)) (node (node (lf 1288081174635470870) (lf 7822320290746845429784) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 46734412161093) (lf 950367282642059272) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282160193960349040680) (lf 13154648132) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3547567)) (node (node (lf 31339370061833) (lf 954849988058906654) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092566125297862) (lf 116011630624824) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735783) (lf 1044931877552980016) (lf 140203907735783) (lf 140203907735783)) (lf 3506545))))) (node (node (node (node (node (lf 90117) (lf 3342709) (lf 90117) (lf 90117)) (node (lf 97318121824421) (lf 9298086841542593069086) (lf 97318121824421) (lf 97318121824421)) (node (lf 1712209) (lf 1728568) (lf 1712209) (lf 1712209)) (node (lf 140203773485263) (lf 1062952877964492848) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 900803497552822404) (lf 92369916002344) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040468623) (lf 954857684640301100) (lf 16040468623) (lf 16040468623)) (node (lf 1827033) (lf 6567707499954620760076) (lf 1827033) (lf 1827033)) (lf 2023667)) (node (node (lf 1220629) (lf 1080980471888609364) (lf 1220629) (lf 1220629)) (node (lf 846776247694688404) (lf 1080980466318344256) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123709622460577) (lf 846773496901402644) (lf 123709622460577) (lf 123709622460577)) (lf 3408145)) (node (node (lf 105014166282383) (lf 954846689524023320) (lf 105014166282383) (lf 105014166282383)) (node (lf 117111478853765) (lf 14161084424) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257833) (lf 1071986464424575084) (lf 15638257833) (lf 15638257833)) (lf 3342661))) (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 10994736873683535806474) (lf 8264916056523206393896) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7583965261) (lf 1044951125180874820) (lf 7583965261) (lf 7583965261)) (node (lf 62129454063665) (lf 936852088532107314) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11476885643) (lf 1008913530458210348) (lf 11476885643) (lf 11476885643)) (node (lf 35737416605737) (lf 900818886352961588) (lf 35737416605737) (lf 35737416605737)) (node (lf 5973385289) (lf 91268860657676) (lf 5973385289) (lf 5973385289)) (lf 1024123)) (node (node (lf 954862087049461892) (lf 1144052856904466556) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543129) (lf 8265096218100487585864) (lf 4362543129) (lf 4362543129)) (node (lf 1892547) (lf 747687708834709540) (lf 1892547) (lf 1892547)) (lf 3522845)) (node (node (lf 1368227) (lf 9298239960631389061144) (lf 1368227) (lf 1368227)) (node (lf 44535120437257) (lf 1044951121959649300) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 8707655926492527198244) (lf 16040960235) (lf 16040960235)) (lf 3408207))) (node (node (node (lf 11074117765) (lf 1008913529116033048) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 8855337967672552390696) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 942163) (lf 7674476113383164837896) (lf 942163) (lf 942163)) (node (lf 8892402629997261095088) (lf 13154877508) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1171471) (lf 113260637044800) (lf 1171471) (lf 1171471)) (node (lf 434227) (lf 1135006070465986612) (lf 434227) (lf 434227)) (node (lf 1007699) (lf 107761535320076) (lf 1007699) (lf 1007699)) (lf 139104664527037)) (node (node (lf 10330428896601853558792) (lf 9371702677753190219800) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138551150149804) (lf 1135030259721961548) (lf 138551150149804) (lf 138551150149804)) (node (lf 6778560549) (lf 11409817642) (lf 6778560549) (lf 6778560549)) (lf 3162411)) (node (node (lf 8412526040113757855906) (lf 774706002426953758) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8560262142083443769480) (lf 14161313828) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792233005) (lf 114360215797796) (lf 68726792233005) (lf 68726792233005)) (lf 3318163))) (node (node (node (lf 1122313) (lf 86865915412510) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 9371756731943835041836) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 8560036922513145774088) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443662517)) (node (node (lf 3288457225) (lf 116559171977292) (lf 3288457225) (lf 3288457225)) (node (lf 64325255864357) (lf 1008916274136809536) (lf 64325255864357) (lf 64325255864357)) (node (lf 16980386013) (lf 936852086116188174) (lf 16980386013) (lf 16980386013)) (lf 1148555360443678942)) (node (node (lf 10671579283) (lf 8855247886883911794712) (lf 10671579283) (lf 10671579283)) (node (lf 1441187619047669808) (lf 9298240000213807661152) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16040927463) (lf 127554087092280) (lf 16040927463) (lf 16040927463)) (lf 3359035)) (node (node (lf 26940786663433) (lf 86866519392286) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551661581) (lf 116010422566962) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399366828) (lf 104464745218086) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3178861)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 128104984289447) (lf 9298113863140357341214) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436465229) (lf 127557510332520) (lf 5436465229) (lf 5436465229)) (node (lf 17114718415) (lf 8707800048277673082928) (lf 17114718415) (lf 17114718415))) (node (node (lf 1138699) (lf 1008898681950502947) (lf 1138699) (lf 1138699)) (node (lf 12819193999) (lf 7822347323339725979692) (lf 12819193999) (lf 12819193999)) (node (lf 1728711) (lf 792721504743063564) (lf 1728711) (lf 1728711)) (lf 17114783975)) (node (node (lf 46732801155093) (lf 1144030866671910996) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675319459988) (lf 1135030259721961536) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1013431976714698912) (lf 9002812830075578630164) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3522833)) (node (node (lf 8191210140627843072142) (lf 1143997876692156440) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670170696942895236) (lf 950349690858405902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175145161) (lf 16375873652) (lf 16175145161) (lf 16175145161)) (lf 3490121))) (node (node (node (lf 4630585349) (lf 756694357796782104) (lf 4630585349) (lf 4630585349)) (node (lf 1053936882281627786) (lf 8264952085320225423400) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7584096337) (lf 14161674320) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488242360368) (lf 104466221613112) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 106507) (lf 98966985769012) (lf 106507) (lf 106507)) (node (lf 7583703085) (lf 1008905279020466228) (lf 7583703085) (lf 7583703085)) (node (lf 5973286937) (lf 846773496364531724) (lf 5973286937) (lf 5973286937)) (lf 16980599019)) (node (node (lf 204823) (lf 7822131139562495524888) (lf 204823) (lf 204823)) (node (lf 31339638497305) (lf 9298167929425630068808) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990851) (lf 855774099891798052) (lf 1990851) (lf 1990851)) (lf 3473695)) (node (node (lf 88253503491431971867082756) (lf 6641584558137745408030) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99135754527527676485861384) (lf 12617777235) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846282987) (lf 9002812838871671652388) (lf 16846282987) (lf 16846282987)) (lf 3391829))) (node (node (node (lf 13221798021) (lf 1143997876691820568) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 1134999473396219944) (lf 103915460059301) (lf 103915460059301)) (node (lf 1990867) (lf 78074452492296) (lf 1990867) (lf 1990867)) (node (lf 7852679219) (lf 15973449838) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301723143) (lf 123156241842240) (lf 5301723143) (lf 5301723143)) (node (lf 133052988022946) (lf 8265096207105371308084) (lf 133052988022946) (lf 133052988022946)) (node (lf 1810635) (lf 129751768203276) (lf 1810635) (lf 1810635)) (lf 1139548161054572732)) (node (node (lf 10330573028832560971784) (lf 774702703892070424) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8523358271) (lf 1144052852273938508) (lf 8523358271) (lf 8523358271)) (node (lf 15638241445) (lf 1044931881311469616) (lf 15638241445) (lf 15638241445)) (lf 3326251)) (node (node (lf 1368103) (lf 9297933719155262193694) (lf 1368103) (lf 1368103)) (node (lf 5167996939) (lf 950363986120392742) (lf 5167996939) (lf 5167996939)) (node (lf 139104396091627) (lf 846773498109362214) (lf 139104396091627) (lf 139104396091627)) (lf 3473761))) (node (node (node (lf 1677795333) (lf 927848736225869854) (lf 1677795333) (lf 1677795333)) (node (lf 8707709976289488486540) (lf 954857684640202796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 729159) (lf 9127264264) (lf 729159) (lf 729159)) (lf 16980549813)) (node (node (lf 5435924489) (lf 131954482479180) (lf 5435924489) (lf 5435924489)) (node (lf 11363716797751741530132) (lf 113254932774976) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1040479) (lf 747685509006147604) (lf 1040479) (lf 1040479)) (lf 9408965512754617893054)) (node (node (lf 19059081228) (lf 83567984508952) (lf 19059081228) (lf 19059081228)) (node (lf 175926222979120) (lf 950337595827666952) (lf 175926222979120) (lf 175926222979120)) (node (lf 16040911047) (lf 107764757299268) (lf 16040911047) (lf 16040911047)) (lf 3350935)) (node (node (lf 57727112241161) (lf 1080950779504230430) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 950367285460631602) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 855777391849963562) (lf 69826572574799) (lf 69826572574799)) (lf 3342701)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 128104447385737) (lf 9371954882630858309662) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192783) (lf 1540179) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 8781695110963702595632) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2885804043) (lf 1144006672784883747) (lf 2885804043) (lf 2885804043)) (node (lf 16040583335) (lf 8855392013067104190508) (lf 16040583335) (lf 16040583335)) (node (lf 2023647) (lf 1062937482385784844) (lf 2023647) (lf 2023647)) (lf 16510779624)) (node (node (lf 99516071190675) (lf 1135030264486920288) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228325415) (lf 1144052852273938496) (lf 4228325415) (lf 4228325415)) (node (lf 106994141370981130044981282) (lf 9932570644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408153)) (node (node (lf 123156108132504) (lf 9371873814539030609944) (lf 123156108132504) (lf 123156108132504)) (node (lf 6912794631) (lf 1071972719321268238) (lf 6912794631) (lf 6912794631)) (node (lf 8855486620552901755048) (lf 8560036937906308562980) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342667))) (node (node (node (lf 2483200005) (lf 89620398735384) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416811) (lf 92364077531176) (lf 59926672416811) (lf 59926672416811)) (node (lf 132506252353737) (lf 1071986467847127148) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 1062953972912341048) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5167751181) (lf 954870335466537012) (lf 5167751181) (lf 5167751181)) (node (lf 7583834161) (lf 900818886621462580) (lf 7583834161) (lf 7583834161)) (node (lf 14564368537) (lf 855760899175546892) (lf 14564368537) (lf 14564368537)) (lf 2072701)) (node (node (lf 10268893331) (lf 9371657641756916432920) (lf 10268893331) (lf 10268893331)) (node (lf 172631513350194) (lf 1008919572671742028) (lf 172631513350194) (lf 172631513350194)) (node (lf 7315726437) (lf 11007164452) (lf 7315726437) (lf 7315726437)) (lf 3195173)) (node (node (lf 88255274414894044026257412) (lf 7822176178857304195102) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455598217) (lf 950357388916310052) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444023324234301610) (lf 1044925280483213348) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539285))) (node (node (node (lf 2617368583) (lf 878294296917508126) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125901) (lf 8855446054063609479208) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327135043605) (lf 87970057486344) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 130854635290686) (lf 2007157) (lf 2007157))) (node (node (lf 113810124955787) (lf 138549404860480) (lf 113810124955787) (lf 113810124955787)) (node (lf 1482805) (lf 9298167918430513791028) (lf 1482805) (lf 1482805)) (node (lf 1728715) (lf 855771899660582926) (lf 1728715) (lf 1728715)) (lf 2089087)) (node (node (lf 119307817394325) (lf 8855211858086892765208) (lf 119307817394325) (lf 119307817394325)) (node (lf 516127) (lf 8855446074954330406990) (lf 516127) (lf 516127)) (node (lf 16443547845) (lf 97867272749106) (lf 16443547845) (lf 16443547845)) (lf 3244337)) (node (node (lf 15503532199) (lf 810734799445983262) (lf 15503532199) (lf 15503532199)) (node (lf 15772246155) (lf 1062965521677123622) (lf 15772246155) (lf 15772246155)) (node (lf 132507057823917) (lf 855775192826708006) (lf 132507057823917) (lf 132507057823917)) (lf 3162467))) (node (node (node (lf 40134926082057) (lf 1008913529518686238) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819243179) (lf 1144008871808335916) (lf 12819243179) (lf 12819243179)) (node (lf 974931) (lf 104462731952136) (lf 974931) (lf 974931)) (lf 139104664461525)) (node (node (lf 1225023082331226124) (lf 139651063988300) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 134702859460787) (lf 138546787221568) (lf 134702859460787) (lf 134702859460787)) (node (lf 2089183) (lf 1098966279941685268) (lf 2089183) (lf 2089183)) (lf 3285391)) (node (node (lf 19059081228) (lf 1080947480969347096) (lf 19059081228) (lf 19059081228)) (node (lf 1630403) (lf 116007603994632) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 1062953976402378814) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473729)) (node (node (lf 31338833158153) (lf 8855337962174994251806) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929432590) (lf 1098994319501459506) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735787) (lf 97868346441776) (lf 140203907735787) (lf 140203907735787)) (lf 3408241)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 8560081976655523119240) (lf 6641602578033813061672) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62127843418185) (lf 1062965523287736382) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 855781789896474674) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11476770955) (lf 94568939257900) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176731369638) (lf 9371954890327439704108) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 2023575) (lf 6493992581253686394892) (lf 2023575) (lf 2023575)) (lf 16376463576)) (node (node (lf 117110136283269) (lf 1144046255204073507) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543157) (lf 1080973869248512072) (lf 4362543157) (lf 4362543157)) (node (lf 1876163) (lf 104463537258516) (lf 1876163) (lf 1876163)) (lf 3391773)) (node (node (lf 319523) (lf 9371900836136794882072) (lf 319523) (lf 319523)) (node (lf 15503843527) (lf 950356288330924052) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 8707628904894762926116) (lf 7315742763) (lf 7315742763)) (lf 3457357))) (node (node (node (lf 10000343173) (lf 107212584878104) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 1080956277062369320) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898670280) (lf 15973638254) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057856689) (lf 13959299128) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 94567463469188) (lf 109962102112320) (lf 94567463469188) (lf 94567463469188)) (node (lf 16174686377) (lf 927840484519936052) (lf 16174686377) (lf 16174686377)) (node (lf 1777865) (lf 12617613324) (lf 1777865) (lf 1777865)) (lf 1711436586065756268)) (node (node (lf 10671546503) (lf 7822176175558769311768) (lf 10671546503) (lf 10671546503)) (node (lf 139100905971885) (lf 1080980466318344268) (lf 139100905971885) (lf 139100905971885)) (node (lf 7315693637) (lf 1044926383753330726) (lf 7315693637) (lf 7315693637)) (lf 3211559)) (node (node (lf 99517145063557) (lf 9371702681051725103134) (lf 99517145063557) (lf 99517145063557)) (node (lf 8560262142083443769540) (lf 1044951123033391140) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129722662989) (lf 1062952877159186468) (lf 62129722662989) (lf 62129722662989)) (lf 3359067))) (node (node (node (lf 13355786375) (lf 810734798842003486) (lf 13355786375) (lf 13355786375)) (node (lf 103915728511117) (lf 9372026945722454507560) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510330671253) (lf 846766899026231304) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724904574675183108148) (lf 8781695128555888640080) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 927828394254614662) (lf 109964249628744) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 29140480991253) (lf 9372080995515052818484) (lf 29140480991253) (lf 29140480991253)) (node (lf 1663131) (lf 6567833601843698991118) (lf 1663131) (lf 1663131)) (lf 14093884494345342271550)) (node (node (lf 972865490711134356) (lf 810731500911099928) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 17114325151) (lf 9371954912317672259668) (lf 17114325151) (lf 17114325151)) (node (lf 7449944167) (lf 11946688562) (lf 7449944167) (lf 7449944167)) (lf 3359031)) (node (node (lf 31338833174565) (lf 8855247890182446678046) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710733) (lf 14161362986) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298240007368016167084) (lf 1044938478783889446) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178857))) (node (node (node (lf 110511187370117) (lf 1135014319085289502) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879637135) (lf 8855337969871575646252) (lf 11879637135) (lf 11879637135)) (node (lf 581655) (lf 127552476479496) (lf 581655) (lf 581655)) (lf 2023543)) (node (node (lf 10134659219) (lf 1135020368882270286) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 1080977167783411776) (lf 103915996881045) (lf 103915996881045)) (node (lf 1585320401457315920) (lf 846766899831537684) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3514795)) (node (node (lf 1288081174635470862) (lf 8265042148516679974936) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 97926681079912863791333380) (lf 1044951121154342920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807456308923179341512744) (lf 1071971071261786192) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178821)) (node (node (lf 57728186064937) (lf 1080950779504328734) (lf 57728186064937) (lf 57728186064937)) (node (lf 8191291231262545068174) (lf 127557509644344) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 11811618864) (lf 16175194343) (lf 16175194343)) (lf 3539313))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 92919941079177) (lf 9371873817837565493278) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523156041) (lf 116011228954686) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718443) (lf 12617908272) (lf 17114718443) (lf 17114718443))) (node (node (lf 900812293645844612) (lf 107213658521640) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12819194023) (lf 1080958476085723180) (lf 12819194023) (lf 12819194023)) (node (lf 1777863) (lf 846758103201513484) (lf 1777863) (lf 1777863)) (lf 2089207)) (node (node (lf 5704425491) (lf 1135023662652096547) (lf 5704425491) (lf 5704425491)) (node (lf 1098981675319574692) (lf 1135023662652096576) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1013431976714764496) (lf 96766955749396) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3440913)) (node (node (lf 8191075032088930599054) (lf 1008889885857775640) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1026937276696404162) (lf 87970326142988) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16175145189) (lf 1099008062188847212) (lf 16175145189) (lf 16175145189)) (lf 3375433))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 9297933724652820332584) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192777) (lf 1062965523690389572) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 1098981675117740082) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13624500363) (lf 1080958479508570156) (lf 13624500363) (lf 13624500363)) (node (lf 3288703017) (lf 98961147297844) (lf 3288703017) (lf 3288703017)) (node (lf 5973385241) (lf 6494019602851450667020) (lf 5973385241) (lf 5973385241)) (lf 1040507)) (node (node (lf 954862087250813060) (lf 6198817661073102192664) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825541145) (lf 8855392028460266979400) (lf 3825541145) (lf 3825541145)) (node (lf 1990891) (lf 792723705108496420) (lf 1990891) (lf 1990891)) (lf 3359007)) (node (node (lf 1400995) (lf 9372026936926361485336) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485877828) (lf 1062965520469164052) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846266603) (lf 96768029491236) (lf 16846266603) (lf 16846266603)) (lf 3457359))) (node (node (node (lf 13221601413) (lf 1080953530968047640) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 9371846801737359360040) (lf 97318390292645) (lf 97318390292645)) (node (lf 679955) (lf 76974940848136) (lf 679955) (lf 679955)) (node (lf 1085498367919390896) (lf 13960183888) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2080497675) (lf 113262784528448) (lf 2080497675) (lf 2080497675)) (node (lf 417811) (lf 1144013269854945332) (lf 417811) (lf 417811)) (node (lf 1007691) (lf 8707800028486463782924) (lf 1007691) (lf 1007691)) (lf 139104664395965)) (node (node (lf 10330573011789929414664) (lf 6641602569237720039448) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564735) (lf 1144037459110920268) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 801737501433020464) (lf 15906709733) (lf 15906709733)) (lf 3195179)) (node (node (lf 8412490009117514285188) (lf 7822194193255813709854) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443753096) (lf 950357389050527782) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 110016824881924623630630956) (lf 129753378816036) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3375457))) (node (node (node (lf 1677795335) (lf 107212987432990) (lf 1677795335) (lf 1677795335)) (node (lf 6936768500368374268044) (lf 900814488306450476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9002984002601856041108) (lf 846773496096096264) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104664576213)) (node (node (lf 5435940873) (lf 116561319460940) (lf 5435940873) (lf 5435940873)) (node (lf 64325255864341) (lf 1080973869248479296) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980353237) (lf 12617629710) (lf 16980353237) (lf 16980353237)) (lf 1148555360443547838)) (node (node (lf 10671579275) (lf 9297969744653746339864) (lf 10671579275) (lf 10671579275)) (node (lf 175926223028280) (lf 9372026976508780085344) (lf 175926223028280) (lf 175926223028280)) (node (lf 16577798375) (lf 134151156957240) (lf 16577798375) (lf 16577798375)) (lf 3391803)) (node (node (lf 57727649128487) (lf 927828389891932190) (lf 57727649128487) (lf 57727649128487)) (node (lf 12248998395249496195084) (lf 103366039068722) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1957999) (lf 107763280150566) (lf 1957999) (lf 1957999)) (lf 3195245)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 9371900839435329765406) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412361) (lf 129756533588076) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372026984762366017742) (lf 8781587024572645507120) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1006739467) (lf 1008898686447255592) (lf 1006739467) (lf 1006739467)) (node (lf 16040583339) (lf 8855364991469339918380) (lf 16040583339) (lf 16040583339)) (node (lf 2023635) (lf 855771899526365196) (lf 2023635) (lf 2023635)) (lf 16577896681)) (node (node (lf 5704425477) (lf 1080987066810892384) (lf 5704425477) (lf 5704425477)) (node (lf 4228325427) (lf 1144037459110920256) (lf 4228325427) (lf 4228325427)) (node (lf 1013431976446263456) (lf 97866467393556) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227925)) (node (node (lf 8191210140077751713934) (lf 8265069170114444247064) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276495052932) (lf 950350790370050062) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175145129) (lf 6272640672762163413028) (lf 16175145129) (lf 16175145129)) (lf 3539273))) (node (node (node (lf 1409392645) (lf 878294296514854936) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 8855247895680004816936) (lf 1417261) (lf 1417261)) (node (lf 123709085573321) (lf 1071984268823871592) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312604388730732592) (lf 127555966140472) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 106501) (lf 107214463828020) (lf 106501) (lf 106501)) (node (lf 4362477609) (lf 1080962874132135988) (lf 4362477609) (lf 4362477609)) (node (lf 15101272277) (lf 7010555458514021908492) (lf 15101272277) (lf 15101272277)) (lf 17114816755)) (node (node (lf 2080563219) (lf 8264852997332330070040) (lf 2080563219) (lf 2080563219)) (node (lf 35737953443865) (lf 9371954905720602493000) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990819) (lf 936838893184614436) (lf 1990819) (lf 1990819)) (lf 3490079)) (node (node (lf 88255274414894044227608610) (lf 756691603112132638) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128107132035271) (lf 116012436684880) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 97867541135396) (lf 16040943819) (lf 16040943819)) (lf 3424597))) (node (node (node (lf 1105927) (lf 1143997876692082712) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 1144006672785178664) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 846758102933078024) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 16376103028) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301854223) (lf 123158389325888) (lf 5301854223) (lf 5301854223)) (node (lf 1089970077883973778) (lf 8855392017465150701620) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2056413) (lf 130851279847436) (lf 2056413) (lf 2056413)) (lf 1139548160517701820)) (node (node (lf 88520954929301) (lf 7600833261072361553944) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362592287) (lf 8265096221399022469198) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 1062946279820984368) (lf 16443613413) (lf 16443613413)) (lf 3457325)) (node (node (lf 6912548903) (lf 9371720695450234617886) (lf 6912548903) (lf 6912548903)) (node (lf 99740291179273090748661770) (lf 950367284655325222) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507057873069) (lf 8560081975002093977638) (lf 132507057873069) (lf 132507057873069)) (lf 3490145))) (node (node (node (lf 2751668233) (lf 954852741804097566) (lf 2751668233) (lf 2751668233)) (node (lf 8707709974640019669132) (lf 1008900880973955116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 974937) (lf 936852085713534984) (lf 974937) (lf 974937)) (lf 16443547861)) (node (node (lf 5436219405) (lf 138549404860492) (lf 5436219405) (lf 5436219405)) (node (lf 11363716797751741415444) (lf 116553870311488) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 778271) (lf 801728704534691860) (lf 778271) (lf 778271)) (lf 3187075)) (node (node (lf 2326548) (lf 927825091357048856) (lf 2326548) (lf 2326548)) (node (lf 565315) (lf 950340894362599432) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 114361827065936) (lf 16040911015) (lf 16040911015)) (lf 3375425)) (node (node (lf 31339370061861) (lf 1134993975837982750) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644900102929465414) (lf 1044951123972915250) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438324303) (lf 1062952877561839658) (lf 69826438324303) (lf 69826438324303)) (lf 3162479)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 128104984289417) (lf 9298239963929923944478) (lf 128104984289417) (lf 128104984289417)) (node (lf 6510223439) (lf 1728700) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946225) (lf 8781713125362212110384) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5033517067) (lf 1144006672785104936) (lf 5033517067) (lf 5033517067)) (node (lf 16040386703) (lf 9371900847131911159852) (lf 16040386703) (lf 16040386703)) (node (lf 1826967) (lf 1071944681640542220) (lf 1826967) (lf 1826967)) (lf 16510779608)) (node (node (lf 99516071190661) (lf 1144037463741677664) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544570687526) (lf 927851479636213832) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1892581) (lf 936852086518841364) (lf 1892581) (lf 1892581)) (lf 3424537)) (node (node (lf 15033704606) (lf 8265096191712208519192) (lf 15033704606) (lf 15033704606)) (node (lf 13893181639) (lf 14161133582) (lf 13893181639) (lf 13893181639)) (node (lf 1925227) (lf 91270471270436) (lf 1925227) (lf 1925227)) (lf 3375437))) (node (node (node (lf 4630683653) (lf 107212584779800) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 927833887450071080) (lf 24741897609229) (lf 24741897609229)) (node (lf 123159329751240) (lf 1099008065611399276) (lf 123159329751240) (lf 123159329751240)) (node (lf 132507192074417) (lf 1071961172301299768) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5167751181) (lf 1008905283517022260) (lf 5167751181) (lf 5167751181)) (node (lf 11216124835161333661736) (lf 7822320306140008218676) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15101272265) (lf 9395699724) (lf 15101272265) (lf 15101272265)) (lf 1711436586065756268)) (node (node (lf 10671562903) (lf 6346436649659320827928) (lf 10671562903) (lf 10671562903)) (node (lf 172631513350186) (lf 1080977167783411788) (lf 172631513350186) (lf 172631513350186)) (node (lf 7852597349) (lf 792724804620124198) (lf 7852597349) (lf 7852597349)) (lf 3227941)) (node (node (lf 99517413531813) (lf 8264898036627138740254) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595131529) (lf 116009483042852) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 1098968476816965668) (lf 1941613) (lf 1941613)) (lf 3359063))) (node (node (node (lf 9597689991) (lf 774708756708950046) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511141) (lf 9298167911833444024360) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544308436063486623812) (lf 10738532360) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 68727329415253) (lf 114362363281476) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13892706443) (lf 138551552344128) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579237) (lf 9371954894725486215220) (lf 31339638579237) (lf 31339638579237)) (node (lf 2056403) (lf 10738581518) (lf 2056403) (lf 2056403)) (lf 14093884496544902529118)) (node (node (lf 119307817394313) (lf 9297933715856727310360) (lf 119307817394313) (lf 119307817394313)) (node (lf 1040447) (lf 9298167932724164952142) (lf 1040447) (lf 1040447)) (node (lf 16443547813) (lf 103366039699506) (lf 16443547813) (lf 16443547813)) (lf 3375413)) (node (node (lf 1035920284480454790) (lf 7600869293167915466782) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928820162635) (lf 1071972720931880998) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091565) (lf 1044926379994841126) (lf 139104396091565) (lf 139104396091565)) (lf 3228003))) (node (node (node (lf 92919001325703) (lf 1080953531370700830) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879669903) (lf 900814488574951468) (lf 11879669903) (lf 11879669903)) (node (lf 679959) (lf 7674728314962298044424) (lf 679959) (lf 679959)) (lf 139104664461493)) (node (node (lf 1225023082331226120) (lf 954876383787122766) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 99517816152213) (lf 139646433067072) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826975) (lf 10738630676) (lf 1826975) (lf 1826975)) (lf 3293443)) (node (node (lf 1302559) (lf 1134990677303099416) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 116011094310920) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 12751994942) (lf 1908841) (lf 1908841)) (lf 3506497)) (node (node (lf 57728185999397) (lf 9298059819944828796958) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405666967695) (lf 14161428530) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090831) (lf 103365904629808) (lf 132507192090831) (lf 132507192090831)) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 1044928033423917192) (lf 774711499179786280) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436448841) (lf 1071972722542493758) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695761) (lf 1098976173398360114) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624254603) (lf 107213926957100) (lf 13624254603) (lf 13624254603)) (node (lf 1071953479747289230) (lf 9298239971626505338924) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 9076798002143725928598) (lf 846766899294666764) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2056315)) (node (node (lf 810731505810817156) (lf 1144046257687216240) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639465) (lf 1135017065582264392) (lf 3825639465) (lf 3825639465)) (node (lf 1876131) (lf 114359142055956) (lf 1876131) (lf 1876131)) (lf 3440925)) (node (node (lf 352291) (lf 8855446045267516456984) (lf 352291) (lf 352291)) (node (lf 13893165191) (lf 950357387842568212) (lf 13893165191) (lf 13893165191)) (node (lf 7449960523) (lf 792723698129174564) (lf 7449960523) (lf 7449960523)) (lf 3490125))) (node (node (node (lf 11074084997) (lf 927848735823216664) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 1134999473396121640) (lf 59926672416805) (lf 59926672416805)) (node (lf 131956429430984) (lf 720652915320127496) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057660081) (lf 16375513144) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11543879818) (lf 109964249595968) (lf 11543879818) (lf 11543879818)) (node (lf 132503030833321) (lf 954862082686812212) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564270233) (lf 7231979437793722482700) (lf 14564270233) (lf 14564270233)) (lf 208915598835820)) (node (node (lf 711652314142883974) (lf 8264898033328603856920) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12685050028) (lf 1135023662652096588) (lf 12685050028) (lf 12685050028)) (node (lf 7315693605) (lf 11141382182) (lf 7315693605) (lf 7315693605)) (lf 3227943)) (node (node (lf 99517413499013) (lf 6641602572536254922782) (lf 99517413499013) (lf 99517413499013)) (node (lf 7969930299079227113608) (lf 1062965521542905892) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727060930637) (lf 1098981674178215972) (lf 68727060930637) (lf 68727060930637)) (lf 3391835))) (node (node (node (lf 10134610055) (lf 878300893987373086) (lf 10134610055) (lf 10134610055)) (node (lf 130304812916909) (lf 810742495222071340) (lf 130304812916909) (lf 130304812916909)) (node (lf 134704470204565) (lf 8560027915313891016712) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936101521842143284) (lf 8781713142954398154832) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1006739465) (lf 927851487487967304) (lf 1006739465) (lf 1006739465)) (node (lf 64324987412517) (lf 109956263641152) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056347) (lf 846773496498749454) (lf 2056347) (lf 2056347)) (lf 115457101795695841518534718)) (node (node (lf 972861642219094152) (lf 7600869289869380583448) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17047216286) (lf 9298239993616737894484) (lf 17047216286) (lf 17047216286)) (node (lf 7047274535) (lf 12617777208) (lf 7047274535) (lf 7047274535)) (lf 3408183)) (node (node (lf 22542605918217) (lf 9297969747952281223198) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162629) (lf 950357389721616432) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218402152620) (lf 12617826342) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3211625))) (node (node (node (lf 110512261111941) (lf 1144003926154002462) (lf 110512261111941) (lf 110512261111941)) (node (lf 16040468647) (lf 9298059827641410191404) (lf 16040468647) (lf 16040468647)) (node (lf 974871) (lf 720654015100207116) (lf 974871) (lf 974871)) (lf 8523800679)) (node (node (lf 10403094675) (lf 1144027568137027662) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460773) (lf 1135020364117164096) (lf 134702859460773) (lf 134702859460773)) (node (lf 193520556818520) (lf 9002749779680795328532) (lf 193520556818520) (lf 193520556818520)) (lf 3547567)) (node (node (lf 10551960982613777367054) (lf 8855337958876459368472) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115941660810297348) (lf 1062965519663857672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175145191) (lf 1062977066146562152) (lf 16175145191) (lf 16175145191)) (lf 3227973)) (node (node (lf 57727649128457) (lf 1134993975838081054) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092566125297806) (lf 129756532932664) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735759) (lf 855787295105073200) (lf 140203907735759) (lf 140203907735759)) (lf 3178869))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 128104447402149) (lf 8265096195010743402526) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750412365) (lf 116011631607876) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452495) (lf 104465416306736) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 900812294652502150) (lf 107213658619944) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11476983951) (lf 1135001672419475500) (lf 11476983951) (lf 11476983951)) (node (lf 2023641) (lf 7674512144379207122956) (lf 2023641) (lf 2023641)) (lf 2023655)) (node (node (lf 3556974613) (lf 1135023662652096579) (lf 3556974613) (lf 3556974613)) (node (lf 1098981675319574676) (lf 1144030862041055296) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8302034753247350751392) (lf 801722101290909716) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3457297)) (node (node (lf 8191210140627843104918) (lf 1080947480969445400) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 954873085387358340) (lf 116011094343692) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638241481) (lf 15839002732) (lf 15638241481) (lf 15638241481)) (lf 3408201))) (node (node (node (lf 7158066364012550996100) (lf 734173610880778264) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 9371720700947792756776) (lf 15772000427) (lf 15772000427)) (node (lf 6510223433) (lf 14161576004) (lf 6510223433) (lf 6510223433)) (node (lf 111225344864161882050265136) (lf 12617924658) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7453250302387237781643) (lf 1080971124496269356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362477613) (lf 927840484519837748) (lf 4362477613) (lf 4362477613)) (node (lf 6510288969) (lf 846770197829599244) (lf 6510288969) (lf 6510288969)) (lf 17114833147)) (node (node (lf 1237015) (lf 711652308303462424) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 9371900862525073948744) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925315) (lf 801730904363253796) (lf 1925315) (lf 1925315)) (lf 3408159)) (node (node (lf 1466531) (lf 9372080980121890029592) (lf 1466531) (lf 1466531)) (node (lf 99135164195684672269221896) (lf 1071972719723921428) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726091) (lf 801730897383931940) (lf 15906726091) (lf 15906726091)) (lf 3490127))) (node (node (node (lf 11074183301) (lf 1080971123154092056) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511147) (lf 954855485617045544) (lf 103915728511147) (lf 103915728511147)) (node (lf 1745107) (lf 720654014831771656) (lf 1745107) (lf 1745107)) (node (lf 1085498367650955440) (lf 15570796648) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5301723147) (lf 116559171977280) (lf 5301723147) (lf 5301723147)) (node (lf 942131) (lf 8855364995867386429492) (lf 942131) (lf 942131)) (node (lf 1558312547588390986) (lf 114358605185036) (lf 1558312547588390986) (lf 1558312547588390986)) (lf 1139548161054703836)) (node (node (lf 10330573028832560988180) (lf 774702703086764056) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 532543) (lf 1135039055815114828) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 96767761121328) (lf 16443580645) (lf 16443580645)) (lf 3244331)) (node (node (lf 8412526037914533249156) (lf 8264916051025648255006) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 116009617260582) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 134151425392676) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3408225))) (node (node (node (lf 2751537159) (lf 900827138461597726) (lf 2751537159) (lf 2751537159)) (node (lf 8707709976289488486564) (lf 94563100786732) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002017000365523092) (lf 8560081958509419560968) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980549861)) (node (node (lf 5436219407) (lf 123158389325900) (lf 5436219407) (lf 5436219407)) (node (lf 64324987297813) (lf 1135017065582231616) (lf 64324987297813) (lf 64324987297813)) (node (lf 794719) (lf 104463134605326) (lf 794719) (lf 794719)) (lf 1148555359906676926)) (node (node (lf 86871821664394) (lf 9371756720948718764056) (lf 86871821664394) (lf 86871821664394)) (node (lf 175926223028272) (lf 9372081019704308629600) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638257863) (lf 1310776) (lf 15638257863) (lf 15638257863)) (lf 3506491)) (node (node (lf 31338833174537) (lf 954849988058808350) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124497688531386380) (lf 116011094655026) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 69826572574827) (lf 846773498377797674) (lf 69826572574827) (lf 69826572574827)) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 97318121808009) (lf 8855446048566051340318) (lf 97318121808009) (lf 97318121808009)) (node (lf 62127843434569) (lf 130856045215854) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 114361021104176) (lf 1974385) (lf 1974385))) (node (node (lf 2885787659) (lf 1008898681950724136) (lf 2885787659) (lf 2885787659)) (node (lf 16040419471) (lf 9298086849239174463532) (lf 16040419471) (lf 16040419471)) (node (lf 1728663) (lf 882793497290637324) (lf 1728663) (lf 1728663)) (lf 16443580633)) (node (node (lf 5704687637) (lf 1080987068958376032) (lf 5704687637) (lf 5704687637)) (node (lf 3825623079) (lf 1135039055815114816) (lf 3825623079) (lf 3825623079)) (node (lf 827459) (lf 103364025581588) (lf 827459) (lf 827459)) (lf 3326229)) (node (node (lf 123705863954585) (lf 8855364980474223640600) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630279) (lf 950357387439915022) (lf 1630279) (lf 1630279)) (node (lf 132506789159081) (lf 6494001601647080685604) (lf 132506789159081) (lf 132506789159081)) (lf 3244363))) (node (node (node (lf 2483134469) (lf 878296495538143256) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 9371756729744811786280) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178595529) (lf 1099005866588143720) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107241) (lf 134153036005432) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 368653) (lf 927840490224205876) (lf 368653) (lf 368653)) (node (lf 62126769446953) (lf 1135006070465888308) (lf 62126769446953) (lf 62126769446953)) (node (lf 14564368585) (lf 8707655913298387664908) (lf 14564368585) (lf 14564368585)) (lf 17114816747)) (node (node (lf 253975) (lf 8855148807692109463576) (lf 253975) (lf 253975)) (node (lf 11511056563710483300376) (lf 9372081006510169096264) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1597603) (lf 1044925284241702948) (lf 1597603) (lf 1597603)) (lf 3522847)) (node (node (lf 88255274378863047984037892) (lf 7379454321087469649950) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147913) (lf 1310803) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 103365099323428) (lf 16040943787) (lf 16040943787)) (lf 3473749))) (node (node (node (lf 1006706695) (lf 1144021517937393688) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 8855364989270316662824) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 7231790284410349322248) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 107764890763326) (lf 16577880243) (lf 16577880243))) (node (node (lf 9961593097067773902854) (lf 131952334995520) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1089970077883973778) (lf 9371900851529957670964) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1810587) (lf 134149814779916) (lf 1810587) (lf 1810587)) (lf 9335178535360133824700)) (node (node (lf 88520954929289) (lf 7822194189957278826520) (lf 88520954929289) (lf 88520954929289)) (node (lf 8523358271) (lf 8855392031758801862734) (lf 8523358271) (lf 8523358271)) (node (lf 15906676933) (lf 1071953479075741744) (lf 15906676933) (lf 15906676933)) (lf 3178801)) (node (node (lf 10847144904496058220550) (lf 810734798640676894) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772278987) (lf 950373881725190182) (lf 15772278987) (lf 15772278987)) (node (lf 139104127639725) (lf 96768163708966) (lf 139104127639725) (lf 139104127639725)) (lf 3514795))) (node (node (node (lf 4899151881) (lf 954870333990141982) (lf 4899151881) (lf 4899151881)) (node (lf 8707709976289488437388) (lf 1080958476085624876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 729111) (lf 1044938476770623496) (lf 729111) (lf 729111)) (lf 16443547829)) (node (node (lf 5436219401) (lf 138551552344140) (lf 5436219401) (lf 5436219401)) (node (lf 103915996995749) (lf 123151745384512) (lf 103915996995749) (lf 103915996995749)) (node (lf 1843423) (lf 87970862792724) (lf 1843423) (lf 1843423)) (lf 3227907)) (node (node (lf 2326540) (lf 954846689523925016) (lf 2326540) (lf 2326540)) (node (lf 614467) (lf 950350789967396872) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1540256) (lf 16577781927) (lf 16577781927)) (lf 3408193)) (node (node (lf 26940786647049) (lf 1144001175226941470) (lf 26940786647049) (lf 26940786647049)) (node (lf 100948774286038799349235726) (lf 1062965522482430002) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438291535) (lf 12617859114) (lf 69826438291535) (lf 69826438291535)) (lf 3342703)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 792726454291169416) (lf 9372026940224896368670) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7583965263) (lf 1540191) (lf 7583965263) (lf 7583965263)) (node (lf 62129856913489) (lf 129754184122416) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9597722763) (lf 1144021519011135528) (lf 9597722763) (lf 9597722763)) (node (lf 16040583311) (lf 8855446056262632734764) (lf 16040583311) (lf 16040583311)) (node (lf 2023623) (lf 10738565132) (lf 2023623) (lf 2023623)) (lf 135256306680024)) (node (node (lf 117108257235077) (lf 1135039058432458864) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544570687510) (lf 954873077803089992) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1925349) (lf 1098981673104474132) (lf 1925349) (lf 1925349)) (lf 3522841)) (node (node (lf 15033704600) (lf 8855392002071987912728) (lf 15033704600) (lf 15033704600)) (node (lf 15503794375) (lf 950349691261059092) (lf 15503794375) (lf 15503794375)) (node (lf 7449976939) (lf 6494019616045590200356) (lf 7449976939) (lf 7449976939)) (lf 3391821))) (node (node (node (lf 4630814725) (lf 900827138058944536) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 954855485616947240) (lf 59926403964965) (lf 59926403964965)) (node (lf 131955422773448) (lf 15839420524) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507191877809) (lf 12751192120) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 94567463469188) (lf 1008913530995081268) (lf 94567463469188) (lf 94567463469188)) (node (lf 11879686313) (lf 9298059832039456702516) (lf 11879686313) (lf 11879686313)) (node (lf 1843417) (lf 936852085981970444) (lf 1843417) (lf 1843417)) (lf 208915598884980)) (node (node (lf 10268893319) (lf 756688304577249304) (lf 10268893319) (lf 10268893319)) (node (lf 172631513251882) (lf 1135020364117164108) (lf 172631513251882) (lf 172631513251882)) (node (lf 7047258149) (lf 91270202982438) (lf 7047258149) (lf 7047258149)) (lf 3326245)) (node (node (lf 95119098552453) (lf 8855193846986918133790) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107668971721) (lf 116011094540324) (lf 128107668971721) (lf 128107668971721)) (node (lf 68727060930667) (lf 11006312484) (lf 68727060930667) (lf 68727060930667)) (lf 3424599))) (node (node (node (lf 10134560903) (lf 878296495940796446) (lf 10134560903) (lf 10134560903)) (node (lf 97318390243469) (lf 9371954888128416448552) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544182333624451366932) (lf 6125057697579801018376) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 68727329300565) (lf 129755526299716) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10671480967) (lf 139648916504640) (lf 10671480967) (lf 10671480967)) (node (lf 31339638579221) (lf 9298239976024551850036) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728667) (lf 6494001589552452780046) (lf 1728667) (lf 1728667)) (lf 14093884496544902398014)) (node (node (lf 720660063086346376) (lf 9371720692151699734552) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8523341855) (lf 8855446078252865290324) (lf 8523341855) (lf 8523341855)) (node (lf 15369543845) (lf 855781796473192498) (lf 15369543845) (lf 15369543845)) (lf 3424565)) (node (node (lf 1384489) (lf 7822230222052832739358) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 1098994318696153126) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127590573) (lf 11140530214) (lf 139104127590573) (lf 139104127590573)) (lf 3342691))) (node (node (node (lf 110511187370119) (lf 1080971123556745246) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040468651) (lf 7822320301741961707564) (lf 16040468651) (lf 16040468651)) (node (lf 778263) (lf 107761266884616) (lf 778263) (lf 778263)) (lf 139104664330421)) (node (node (lf 1225023082331209736) (lf 1008919579315667022) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 134702322573477) (lf 954876376337989696) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843297) (lf 6567779561946705330196) (lf 1843297) (lf 1843297)) (lf 3326211)) (node (node (lf 1288081172555022350) (lf 1143997876692058136) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1613893) (lf 950363984107126792) (lf 1613893) (lf 1613893)) (node (lf 62129453998121) (lf 1062957274937262148) (lf 62129453998121) (lf 62129453998121)) (lf 3522881)) (node (node (lf 57727112224777) (lf 9371846796239801221150) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532684431) (lf 14161510456) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194347) (lf 855780690384846896) (lf 16175194347) (lf 16175194347)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 1044931881915941000) (lf 774711499985092648) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 62128917192781) (lf 14161526846) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 11945836594) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10403045515) (lf 954857689941966892) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176731369614) (lf 9372026947921477763116) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1777753) (lf 8707601870102859120652) (lf 1777753) (lf 1777753)) (lf 8523849851)) (node (node (lf 954846693886673028) (lf 1144046255204073539) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825639449) (lf 1144024264971223112) (lf 3825639449) (lf 3825639449)) (node (lf 1925351) (lf 129752305074196) (lf 1925351) (lf 1925351)) (lf 3473693)) (node (node (lf 417827) (lf 9298167903037351002136) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 116008409301012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 846773497975144484) (lf 7449960491) (lf 7449960491)) (lf 3539277))) (node (node (node (lf 13221568645) (lf 954870333587488792) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 1144006672785080360) (lf 59926672416781) (lf 59926672416781)) (node (lf 696403) (lf 630578718380752904) (lf 696403) (lf 696403)) (node (lf 132506789224625) (lf 936853188714823742) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 94567463469188) (lf 10939367488) (lf 94567463469188) (lf 94567463469188)) (node (lf 131953275011240) (lf 1008905279020564532) (lf 131953275011240) (lf 131953275011240)) (node (lf 1777817) (lf 104463000387596) (lf 1777817) (lf 1777817)) (lf 139105067245805)) (node (node (lf 1253401) (lf 8855193843688383250456) (lf 1253401) (lf 1253401)) (node (lf 16912982196) (lf 1144030862041055308) (lf 16912982196) (lf 16912982196)) (node (lf 7852564549) (lf 855777398426681386) (lf 7852564549) (lf 7852564549)) (lf 3326247)) (node (node (lf 125906229502117) (lf 774706001621647390) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560226109437932765320) (lf 1071972720797663268) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930605) (lf 12617809956) (lf 68727060930605) (lf 68727060930605)) (lf 3490139))) (node (node (node (lf 13355835527) (lf 86865713848350) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577741) (lf 810742496027377708) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834406084) (lf 90169080578056) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549875) (lf 129756331606096) (lf 16980549875) (lf 16980549875))) (node (node (lf 3288457229) (lf 1144024269602144328) (lf 3288457229) (lf 3288457229)) (node (lf 64324987412501) (lf 927851479636181056) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956932425629850) (lf 96766553096206) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140204578889967)) (node (node (lf 972865490711134344) (lf 7822230218754297856024) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35738356228145) (lf 9372026969911710318676) (lf 35738356228145) (lf 35738356228145)) (node (lf 7449927719) (lf 104464342564920) (lf 7449927719) (lf 7449927719)) (lf 3424567)) (node (node (lf 57727112241189) (lf 9371756724247253647390) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 116011094638640) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135039063399415980) (lf 7674701309857208188966) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3228009))) (node (node (node (lf 110512261243017) (lf 1144021518340046878) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819243151) (lf 9371846803936382615596) (lf 12819243151) (lf 12819243151)) (node (lf 103367511432038938879508502) (lf 78074720927756) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1040503)) (node (node (lf 12013707411) (lf 1008922875703066708) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460757) (lf 1144027563506122816) (lf 134702859460757) (lf 134702859460757)) (node (lf 193520556818512) (lf 90169885884436) (lf 193520556818512) (lf 193520556818512)) (lf 3244303)) (node (node (lf 105014166282395) (lf 9298059816646293913624) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926681115943859833552900) (lf 1098994316682887176) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132506789404841) (lf 1071984265401319528) (lf 132506789404841) (lf 132506789404841)) (lf 3260741)) (node (node (lf 89462576903014139050622984) (lf 1144001175227039774) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8781650092566125265038) (lf 130856044576824) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114734831) (lf 936852088397889584) (lf 17114734831) (lf 17114734831)) (lf 3228021))))))
set_option maxRecDepth 524288 in
private def p27793 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d827e1c811101e1ae27e0c69f1eb13efe3528f589f7b11fc388881b0f693d661a78f591ec53c3e787881886c71db41b147ff900a1ffa7d4c4eb1f513dde7bb87249f7712a42738e8502f13ee635786ad0a613ede22586ad0ca13b0e2238ec29f6b206c3928e7a9f67111c2314fb1868e0d9a7d7c4e70eda1f14406836709fe188435c46bd8b7a1af27d6c44708bd28863e787cc943f287c3428a210d293bee2d1862f1df53eae07f82c89f5312a47b884fc9f4f12940848f9b0e3620443898fa58256051a510c4bf096212dc49a8a211f3e288a7d1c16d1f433c743894f0782523c1c0bc4e859d0a051a7cfce6f0f8e204438d8f9a9f3b04a47a54f9b821205b272bc5491cad3e66279835b1f2f17fc374408982760e6424e4087810e002c0444f9589c61b2a7c9c12906923d2c392881b0eda0c8c1b24f298b0a3ca2512c72510361db41b34a1f944a287c05e80b119753e4623784fc9f1f0b0c7134f8d8cc219b47c5c6050c1214c27c4c6531f013e1e331866f0a613e162ff86e29eff1a14279865f0cce1a9c7bf4f8382123cc621f8f308e5b0b0c39683330f9e1d9a7c0c6a30d6d3dfe3718f7d8be617e42984f7b89ce39bc3e2881b0e4a39b27bcc4bf02b53cce2758f329eef206c3e24f3389fa1f1440d872510323cca7abc4eb1ead3d762778f5c9eeb0b0c1994f739cde3dc61b28f6f8f9a3db63e787749ed712ec2c586989ed31f147b3c81b10313d9634f8f6389d619fc1a786d69ec313ac33f83590dad3ce61a88f389ebf12a427e4f5d896213842844f5b8dae3d6640c881b0eda0d927abcf0b1e76203c23688110f8e13f27aac6a31ea713b409782c306a60ccc3b288110e4e05e27a8c67f069e3cea79ac4ef1e693d3e1ca83c29e9b20444074f4b89da0d240bc481390263cfc22c4f498f8e39ba7a3c7b10f9e205435b4f458f563d0e40887869e833a4c7374f3f900e1eb279ec43f1e793cde79b83409e7b128422c8ea11cdd3cee275869f1e161b5c407881110393ce6275869f1e16203c4088727103a3cce0bc847d0dad28967998a251e6f19ac19e4f35896e3c62799c6b306813cc622c8f2f8f5a201c38e816c9e5b158c3714f2b8d6e13f4749ce93101d3ca634284f30afa14c435785f30dc53c9e32986b69e4b197c33385309e471f3c3964f159e463c544d44f23897e13d409a815b020604645108f1914463c867378f1f9d2a05b278ec8110e353c6627185089e2b28747898323063624d450d8f151e323c6e0818f089e3312fc0ad8f1789361a5278ac66b06813c4e1a68e7b06ca3c463928f0f90361db2786c4f30d0a1b92785c69f0d6d3c2673d8f0782da3c163928f0390361c622f1c4ef0bc53c063428eff8ce215c62588694835f00dc0d7456f8ae215bc24e4061834615c403040bf808202fa77ec09b016d1bfe39a86fe9df715142ee40c18b52026c129822a817b02f400680c09df329741908a1a9def193c24e4ef58936057217cc1a705f13bce2cf8ef09d5b12142438eac85f303fc17c82ce9de3024c1114eef89c2118a776c4bb0b221a5a775c36d07c60dfa774cec10e611e063e187809dcf1ce43984ee581fe010408e45c98b361722769c7331da60ad2733c1a71ccd200e257849c80c301840ea45ad809216b237cc6f910051a4e34984870d353b2676487428fbf20143ef4ee38e8e1bc475a4ee18ab63b7e30c85789dbb1ffc40287e69db70db429f845306fd3b660d0804705f6072238bc4af08c51bf60a486d18dfa1c5a364c6c9099a1b4202fc05f09393b5e1b8838c9003018424e477f8ac6164a2e2c5c5056a3b4c3f246f38c961dfc37988010cb51bb62cd819d0dd93b563a188090ef53b4e40587508ddb023c1f185c70fc61bb43a182228fd71be43f5473990121ce2768c1a10096155c0e3473d8fc6171a378c6f10e791f5e28986f90fad3b3e1b9805f07ee15ac1cf4ecd8bb23b2e2d285a709bd1d1615a873910121d3a39dc73b10161d12764c8090ec13b1e1b8804b0aae0e22762c3710096155c1c54ec389621192760c8090e853afe02681d48efb20143be4ebd8342012c2ab81c48e6b201439a4ebb8a7a00cc0d940a58b6202941154eb981fe0b3e32682ce8fab1bc43ea85129d6f1d0c40487e28bc7138425685068bbf177c28b85e29d6b067402981ce9d67206c3924eb188fe1ca440387b69d5f01442ae81ce9d5b13bc28186e309b20fe262ec1e503b23172755c4ef096e1422745c4f11d1536360cd8199033a3632754c09b049202da753c5ab0c1939fe73f818d078b059401343bf878a12141df45ad86e211742a9838c8b5716b42d584de9d4b12f40ae4ea3897a057a750c7c71d3f20443d54e9d88ae05ac74dc7ad1d33201c38e4e9782d613ec74ac71b1d2720443e34e9187920f92747c3d108011e9e0d081a304391bee37d87a688ef11f423b86d69d1b13bc2168e8b872a0ffa744c39509de10b41fd4e8789c2138c5054e858e4a206c3884e83897e057a740c6d702c31cb43e7882282af058424481568147028c1154e7f8272058c0c64e7d8566108c05880f29cf713b47384e798b9e175c2984e7786360d1c16183169ceb125c243807f078139ce16182ea9ce30d347364e6f89ce128427e4e6d825e05e2735c4e7085639a625484f8813b026404e84de9ccf03fc1664e65833206ba731c0410171) (ReplayFast.packedGroup 6 0xc847fd814b14fe255c0398087017a413461f414b88c624d41a5907b213a138c2318935064213d42828403055a052c1b087710ee6201c3fb87150e0e03dc058894b14ea04ac2558148a0172044081900aa0f70d2c1908a7912a201cc8518a911446040c0a18715100e1dc41b24ffb9ce229fc4ab90a700e6288c08190a09ce30d2c8554cb388c624d4190893508c63fec6598a9b09de138c282907f080627341a4907a996724d423184eb069642b405e835d055a0d843b6881b0e4a32cc0588e71138542b623189351ff60d2c352907f14f20ab403883610eda1dbc3b8881b1022201c3b1871b0e820ccc16090ad21162982856c66b210e15d4100816d0352040c1844ffb86420d1c85684e7055a3fec7c850ad94fe42ae352903f08da3d6a854d07306c11c8e3bc8722a14f255c53f8a95214b01cc851c10921433e8c0a1509f89c63fe284ec4e320f941ee15683610ee61fdc383907aa137172c29850998d4e4252842c6a72109206640d84eb10321b5a84bc4ef1e31421627985ff210942562798f84a07f139c35284fd143e1f12231c93508c640fa195c32b14b91c5e848871088c71c5c53684e308c6251c49a8ff914ca021c53380bd00e602c46224717926a118c38b506f89ce424c7af506d8d4e40ae27986851f091c5e4a384a909ee139c192812b0e2e1c5440387c91cd2100c0cb8c9088c740ac83684f30d4e1a14371846314da138c7368f370cce1b342d185dc9cdb12fc34a4463a0da1a9c786835b137e139c3538f0d068a12fc73687251036118a836d02b14de12fc49a8a73212a29b427784e30a0a41fc4df82b120de29940388a7320fe26fc27784bf09c61414201904b0e4a206c836509589d640ac537842b09fe424e3e2909190362064835c6a509d60d54835508f8d4a42261ab8f339e6611bc2368e80a0d719fc36b502b897e226c44e8935211240ac53684ef09c6141483f906b137d422625f86851efe1a52815ca73097e40ac532858b210e2974844816d0e32423640d876321171a941aa8f74a113040c0878a2314d5421e3358692a057139c7c887c710221c6c815816e9fcf12cc7f3508586b61b9a841c4f5099e0d6c0c347858f421e12840c43f08ad41fe27a84e30972063c284445f88be0e042ee502fa05e1c5283ec4ef0322142283dca7f209a01c407b5079869a41d277cc3271df141de24e85670b2541d67da8362a0e73c743b747058f12201c382507187220ea2837c40309da10b45338a690bd603341e4903720d20fc2836c701205603da835c40309da3fe42188a6514d2299c03880cd07220f2405880f107de41a63d08700a0cf206c392904aa0cb24d47fc903f94de0afc53380bd056240fa831c10320c312c4511505f86420abc1b4505d8d32159c24e505b8d0a1a5282cc2b101e9415e087816c88c71c643e28e6f14d6111c3348462a0ab13b48258e6d14e60d147865053821e3cc237ac0090f861bd2828c32106d126a627689a89fcf19dc7f3504f9f6a1f12826c0b11511118e2728462a09713b41ac8e6c88c705b40818462a09310fc08184589923299c05e80b108423242823c7c7208b204438d816ea087040c054816aa0833c74381502f900e40ba3d8c7cf0f6140fe0588cb08e171de438549499f961c123d0c81b0f41052e03680711291050e0a5846f028540f6081810f14462a4281dc2df02d940e67e587709447111c51150378162102c07947f58fee1fd278bc4891e2d40d6343857d0d2140ce24e86910b160e7a818c12b1f9d40be3b8836a8e2f051c0a48103020e04240398a5d14d6299422384e50cee1c5a816c66b0d9240b434a4a238cd2288a7f8c4a51fe13f9e22384e51fcd40b62e885cb1f9140ae0588a66a0530ab41b55027888e3f9a812c3651e223d2a811cf4d0edd4086083901f9fc23e840a3501d8d4a0d5c740c4eb1d01406e0588e998e2a3a640b54f5b89d63d6a80cc4e50d9d405e058816a9fd7139c34f8feaa02b1c640b750138e421f3c40a4e819d0205e2808cf1106d1403e7878366a01b2044805c71b02d940263518f46a00f0c5c19990058eba400e4088764a00310fc1bc84548eb7206c3ad4fff8c0a3ff23dac81b0f6a11fa7fec6890d1614c27fdcf6f06d13fe62778433096a14123bbc7790eed1e963fb87a49fef01bc0a44ff58cee13943654ff385660daa7f8c109028d3fbe05e8fed8162325a7e2c4ed06b23f12649c0b119253fae36b8f6909f935a61a3835b1ad13fa61a383649fcf046423144f9894e109427c4fe5813a009a7f1c5851fae14c27f0c10702d93f7e09581449fbb13ac7af87c510361c941ac81789fb701bc0a24fd78b961aac3634fd18a96070a7e3c16d1e073c0c40c4fc58d3e3f147364f91894e109c27d4eef82b6289e081816c944713942314a1f903620647b14a1d8eda1dd440d87cf0e4a1f347c881789437111c77749a99ebe04a43e881790e5f1de43974935943a26a449a83231fa126a67eb8a231436287450f8a27031e3f1c4d44fd986463efa7ebca1f144e28747eac34f1fa713ac3528f631032206c3b687190f8a0d9c0b780ed09fd3f4650f8a271f7e287250dca1b1e2b0d046b74a1b943a359c50d83231269286e50e8d670636286c78a8d6e8ebf201c3af4fcf89523d7c0a38fcd8f923f2e40387149f931a1c34185309f8f1a9473d8fc582c2)) (q (ReplayFast.packedGroup 6 0x1e5a3b5c81b0f6d1d8e40d87628def1dac37b47bf8ed61fba3dec76b0fc11e0e3b58782879b1f0c1e645139012144a3ddc8090fd915863ec85608a271f4c28944c78f82131a3dcc7bf098d1ede3dd84c68f271ef4263447f8f7211fa3c8c7b708fd0f363c883cc8f1f1e3c1e646f78f260f32004c6f700111bbe377800889f3139c27c4fd1825e05e627681789f7f12a427dc4e709f53eae09a81868db713ac36d468b89e61a2a78cc1a71f553b6e2798f18806b00d476d4ef3833a3bca167c1a7059d3a3e2788e8e839306840e441c78342071a1c2c37107090e2e1b8838a8ca3112c32840a3834a028a080c44d0201070e0d081c2838b06840e241c1834207020eac1a303a9142e277850a8a1313bc284450789de141a282c4ef0a09119e223846688c3111c2304465888e11921c3c371070d026604c8e6287130dc41c443fb89e20fea286c4ef0a190e7e1b9839e8457069411543fd89e20ff21fcc4f107f10ffe27883fe880313c420046eb89e61baa371c4f30dc51b9e27986e685a3069c16842cd834e0b32164c1a705910b2e0d382ca831713d40c5418589ea06120c3c4f5030d062627a81888dcb13cc37246e989e61ba27dbc6a71e191a263448fb68183069406040a5834a02927ddc03f01013e5e34a8693206a1a0c7f14f858d5e1ab42fc8f291f0e1a4a0c6c4f503193db627983451f2d39a609584a909ce05247e68e689ebf12ec796c58b0d211a2e3458f2c9e8719cc3328f7c9e3f172c7fe4ef988ae138483244fd926a052c22b84fd0962111c77c8a5d0ce2046434a869308ca126c1da8ea49b5f056c0ab849b00c61a5c2ba83aa89fb13f4536478985ca0b9c6d744fd94ca129c27384570962111c27e87c9100e1e2478f8a5d0ce2046434a869308ca126c2ba8a6706ee057420c806307553c7e0a589351df30b4c1a1831d1c612f861a18d6e9027400c39347158d2a1a14407445788ae1c541c68764901f3f14539469b8cb2204a1c6c4bb113a162c219869b0d32125c1dd83c30aa600fc1c647258e4a206c80a47e389de12ec219850c8f5b139c19290308e2b1c543b2ca6f02961d9449a47aba0d629ca38dc4e71e3e13f238aca6d029629c453584570e2a043c52e858b0942139c25d84fd0f8e2044407889b113a1a4c51186530fc51c562c5871481e3030c05880f08e2b128427384bb09fa1f1c40887ab087e1164329869a88af29ac49a8a6508ae12fc25b894714da042403984e70e29115e5358a65126a1c6c4a3810908ad1e663c38713028a11ec21483a888af39c403984a3087e115c3d588110e263be238dca6b0e3629940a58a71126a1e645f087ac9b0b19648294be1926a29940388a6f05620afc0c789bf09de3f1453986850d321a545f08c690a8e053c83b47ad94d624d4532814b0e361e646c28a6514d61e6453785770f59395e40a879d8f9e1e726c2ca710ca629bc53288a70d261a1c53385df0b2616f41bc8e56902710fc40947b18f6220523d6ca6f14ca29ac538889d14ce177c2de83791afa36146bb854707091e660388a67017a0de420e80b10f5a201c3cc8e91198e10c453447ad894610fc3c487ad075611542ba8f378ca61a4a795c3911d220e9c7a187968e2b3d7c3e488070e2a3be619281428e3729b453284a3029629c438d8a6f08c61f1c408880f0d461ae42de8a669133152c2c947e39e1629ca3a1c063056203da38dca6d09ce2994251843f029629c444c860f09fa1f143e3881b10221d8c3dd871b101e0d0435184c702da1adc35c816f0206043c32986570b3202441ed8a5d0b8e1f8c183880905821d0c11183369ce30de45334a7b89ce3caa409c6b7021e204a511c6850d2a1a643318f28914f194c34a47cd89ce3d7a3b2c2bf056229bc5388a670bbe02f42de80b1195d118e27384fc862b204438d8172829724d423188a702960c5425884b709761d92241c4ed025205e20a5c8a709061a9c0a58463126a3c341a287cd093e12c425d832109ce288c15783611ede13f2511c9531526429453d47cd8d4e3c341a284e7064239c41b0876f0eea20443e7871b0f9a05b40818a231ebe39bc4a74e7186421a9c7868345055e254c1ad89c902523eec081810914462a4a453c4bf062922960d08fd0862b120c3538f0d09e61a14371828108c624d418a88a5055e3812452c14b090622944538a7f8d4e13cc34286e30c0a182479286948ebb19ac34a448388c624d453f8483093e12c425b84bb0eba1d92241c93508c60c842318a7f126a052c7df8a9f12ae0abc241834706c1120e3b888070e2a01b48518483028532ce0818fb294ff118c49a832108c6052c53f893519662a7c54d82af20fe41e44e64cb39f7e118a53fc4bf08c624d41908a7e987f1aac354853094ff118c0a589351ce22a7c157836b0ede1dd440887cf0e361f340b68e6f0907040c53f414b88c624d40a58483090e127c25f84b1096e12ec3b2875d0d4e3e1253cc8070f111d9653c8a9112a201cc19690a28ebb1d74196903f12ad1d7673890a6829741b40a543159e6e1a52174c5d12135052e0a5909f0b16118c49a9087196630fc54d8a61069640f433f908b05861d943b1881110361dbc3ae875506c20c540ec82e899673be449a4c3f8b16421c7388a63187e0d1c0b687211eda0ab41b04c3f8206043c53fca231529052e23189351966) (ReplayFast.packedGroup 6 0x442603a813721e53c7e2e88f1ea20f0f243b55105808a0e1a881c4bf1022440624d815aa1ff163484350fd897e3e5a84ec0cd02f5251e1c88f90902312fc1d4c58d0d3103c61d4894714da20440784e7f894210641bc909c9023040c5328a6b0942204432984591d3e1f1c73f84fa902342bc22b47ab831a1cf606880d7004d03c6535894714ca299c1bc8a6d0942106427d87c71d3e115432987c914f203c440881728a27144c39e45998b321daa078ca6d128e29942138a6b1cde1f4438587c51ece05cc44d889d21f2065409a90f300c601d403c87ab14ce03c43f750fb8d0a1a6287cc4fd02e5428e7bb84fa9ce31a9c27cc6850dc50ea6536894714ca29bc21283a914d613e43e38e9f09421f2453c8e7102e6420422a81030ca620421d4ca6b128e299453684a114de109427d87c7201605cc22b90f9032a01d403c814f075229b44a38a6514de109453584a109f61f147b3889b113a43f4536894714ca29bc2128a6b094213ec3e28f670f42226c44e8a690722428c1f980c321f50ea622b8a6d128e2994537842514d6128427d87c51ece05cc44d889d21f2018c0a7807900ea06541d48a6921fb036487dc7ab0fdd3cde33f907a875329b45378a71128e29942128a6b094213ec3e48a790f8e3d341c883a90aea3cdc7c050f982e643de87790f2a1eb162429850f3897e0572878c5571dad43be09a81948f971e943e550ed826a057a875c47b07dd251e5368a6b128e115a874c1bb004d251e0b9807f0942164423187c71d3e251c08184592102194c873c3771d2d43961a98fd0a1c717ac1f9847b02ed251e4a38ea4a1c318243028f2482e705cc86fcfef14cd437624b8400a1b702c418a50d986ee0f9286bc357090543560228388a1a3317410f50cb8ca642be2c686928d6b0f9c26286b4928f12ec24c849b078242bc34b438d8216196422c4173928e0e34201817321a2299403784ab2196065c28085030862299c53480b11e560ddc1bc8a6b21a719a47d650cb871a065c280894721a229940378403095605cc2188a6914ce02c479583770a060de45358fad017a118486582ff1975432e4a38a6500de0d0c8658c40a1a305cc1c68433032d433e257866d07023eb23ccc3e706571e6c38f4173a18a0e340cb85030a020cac0b98a6b20c219a47d680490d2616442c4838882e7299c058894702121e64867871d02e5433e4a384a51e7e3cdc22c4799928e04242528a67016229bc19585750b22299403783150f31433602a8082a1973174864c083218f005c08e50c594ce29c453785bd0bbe02f40588ccaa1871e9439550498ca64122860c69f0da942f624b8698871b065c8568197217a299c05880bd21821384663841d071a2992860d0a7032d17d629883cf879e17d41fc50bf8b2e14cc2bd85c70f6e1f7285eca6f14ce108c5378a7114ce02f42ef80b10b7a331285dc01d02393d161d58f4508a932ce3298cb2a17340d461f86caa15f194c85750b787220fba85ac03f070d1eae1ad87aaa1670d6c0c650b18a9a1a5a2edc54d0bb542be1bb8454a15b138c85350ab90463c8c0be50a7896e1412852c60107f93da67b484628f5f1e6c3d750a38bd64194539509da1023a7c3e384fa8df70fb431286fb0ff1426e09c8026a0f71a7c36b507989b6100283bc5bd0c5141961ad8fb6a0ab0d4c0bc503f8aea1a5a81ec55307113a762548e9ca06312dc28650158a6e3992750c4fb1d4211627fdc13902013f8e2a483889fbf012c2ab81c89f9f1a9c3714f439e861b8a7c8c3c907d93c1e25886931f5a3ecc2c48ebe9df3415482586a714e53bc67d68fb302360e22775c5910d251af632986690d7a29c275fc04907113aee38c816c9d7319ec34b4e9d9f7e1f247e58fde9d2f12ec2c883c11923125c34b4a1d8a920e123b2c3451f6d0cae22b832b0eca100c50e4765865624d44a3806d19221d9474b808714ce02f40588c3c9d2f01b42198e9699230cac22b8a1d8bc63244536432b88ae12c40cb832b08062872195c457032e138449a894700da12c475c8ef914ca12ac3b2843114ce29a40588f2b06ee0cac74e84609d73115c757c4b114393a76389810306293a5e5368e69864a39a273fc41914cd0cae2588fad06561182739c03f1b5f153c1c44c5d807600fc230405b80b61272195c1030ce20cac0a14a1d89c2141240dc5b50d71204625f8dae88bf111c22f480b897e288a404c4e71f9d201e2768f06900b139c50e46f385b21bca3fbc1a31d7d1fbe27a8e7e8fdb10fc74e47e589ce3a5a376c2390dd91f8618d8e728fb3139c7c841af8a8606ba044c4f501111f4e0cd8ef08f9f14ec77547c383c63172178c2f11d711f060f58eae8ef3066475d417b89da05ea0e7c19b039d088e0ce822286f70db41bd437d86da0df21bfc36d06fd06b60cc81ac836706640d943ef89d20fba22cc43f08b1115621f845489ff139c27f46d789d61b5a0bbc4ed02ed05f6276817c8db313ac36c46d589d61b5236ec4eb0db90fce27483f287db13a41f643f189d20fc20d8c199036106ae0cc81aa8ed31de43b447598ef21d623dcc7cf0f711c263e787088e431f3c390478b8f9e1e2a377c8050ddd1c36402870c8e67202c39947b790161f923cdc7f70f351d363fb874c8e0f1fdc3834791900e1e423a0c8070e811d5e40387568f2720443c947979022))) (q (q (ReplayFast.packedGroup 6 0x7c40f281fd18ad07ae0f581f703be318262cd1b11c0907ae0f58c58a36336fc11d8cbaa35f003c05c51ad861646ae07f82d09be746ac6f98ca7046e32726f9c2391be546ae65c8dbb046a37b28d4c55103893a862508ea0a34f1c2c3e84e1d8942428a70cc0b101ed070e2aa81c29be709046cc4dc59be637ec16c82d705aa38646828e851b4936ae82384fa9b4f3694650823f1b89350e1988d429abf0b5469940a38146137a0f5c1eb1b1d342e6af82d51a55070610781c09a0f00740914cf79a0e342c6d582e519ed342e17182e11a15341e70e8d0705ce369a0b8c0b502e1469620f84faa347025c05c51a1813602e28cfc64907ea19028cec047009611828cdd12708c50f1636683c50d95130639587a50e5213b406683910f2213041f75199898a0fb28cbcfc513b546567d98fad01fe012408e519386a6390288cc3592232412a8c8c1d30ae53d0e791904a89b70ffc1fe849909b6063278fc041008a11821e2c6a71e3e3d0a09dd1850316062409d83c49ffb3ff437451678086459a89cc42322713ffe3728fff0dcd463e70780e9198d46362bd918b8f7a1cda8c4cf771f7d461e33f8feaa30b058c09c8186a307181c1bd4ffb82c63fea8c0c7c70f9920260958808a2ff0fd421c517d807202e28bdc4d90dcd426e09d909a876f042425283b6a2f3422c8019177903a41aa8b9c5bd22e545d6058816ea2e71a8c35c512d85860d4c7105009a25a05f244ec37911391ee63dc88149e8f3d1c22c438d894a1964804838ca2db45b48ba91731bcd45d6117823b194d45ce11a8caaa2db367c8b68d98a2e308bc11e8deca2df08dc701516d84623272742c047090715540e443b782523a1424143ad876e0eb424e516b8ace159424e497b89421294251897aa2d3393471382dd1b7d45368a684faa2cf154413181c8a2cb0de48405163944213ea802c4310a15334625a850898fb4244406431782560b0c1aa867f2116401418b4c4798fa311c0748cd0a2c310ac27f515f810e3112810c31f20414576392904a9013041c404515b816232d233ac6750d9145663f585c6a2af166c29c91558b8e3adc1114f998d0a3e628a9cec10445051e0838146a2a310c4853514f8e4a43927d1cfa30289453640c87c49e9315f43494767a116043c0b687598e421d9a092cf1d1e910486092800f02410bae22c87b30eb20baa3f2c42101621f928a5c1091011452625d858b07753e1634286e51f0a1ba28a3cf290d2545167c08f4d0e4d450e1e491418ed61c6252ec67f14b93cbe0848fc69df312dc25281091e5e3be422c50f9a1f21c6289fc043016d3f1e7e3906aa27b0364200513b8e96088a032c7d700ca002289cc5bd07cd44de1fa843a8d371a7c34d513586a626a2899c16d22633a543e6512f88621804323512da1860fca895c4cb0a09051e18f8146a25339bc893d0670f89449601f8ed6a2470dd426f51218cfe0d547f5511f8bfe1ba288ec07101e9446e2fe83f8a233058436d501d8cfe407288bc5890d25444632c8f80a1f33acc87250eb8ac63ee286fc6e50dd2416c34c86af0d5a43162b185470a6142de737905586a61f147598fd09e4f0d147e84ef98ca6416a727c54d199f168c2984be18c161baa539c5910d3129c606681768f0707bc6fd46078f061cda301c6070c0614c2536cfb31f5a1b1c08b8dae94d70de408787ec82e71b8c37285e5068a05cc1f940d3804e0594069818494d302c42de8cb894cf0e7c24e4a658ce23eca078c0f121bd2976097901c937f033485b489d88aa1ebc1f4479f9d221ebc22a458f8d461daa22bc16501a206120b9c7a90e5e05ea078c79f01e205cc53380b1017a115c2c78fe714ba138c25c8cb50cd23eb46678ec705c632823cfc0f102e6299c058858f1d5e100c22b84e3031e26fc25c842d14d203341e4879f020605ac44dc7191d661e84407d0eb02ed1e7e230837707ca1e7c391816e8ed340dc30a83e68b1f163c081817301e2063c4df8a67016205ac38c8eb31df2115a2c7ca67017a02c4644817301e2115c0a58a6b021e297453380b1017a063c4df84b90cd6421c82d8ccf0b2216241ae8a7308a60e141ab8e4e88af4314078845709c205cc0c789bf1d5e3fe4201843114ce299453480b1079203341c883ef208a1e8a27ec5530709115e27e8a7102e603c422b8a6b031e26fc2c7880e8e2b0ccc3b488168b1f05cc07884b91136227434286990b22160c2c48a651f72128c3718d8514ba18147c344fd82e629c4078818f137e12e438a40f189fa05cc078889b113a4444793817301e212cc536858f14ca129c23187c51d6641540ad811917c1163e87c8f2709fa05cc07884b30b1e01fc0ab8ea30932126c1e0845d0d2d44565108462a21f04dc0424f279e4e29b48878a65094e118c889d00b0f8d4446272866921f93c9e793906101e13c9e7938a70a0ab05cc093813520aa26fa793ca6d221e299425384630f8e3d3487c84fd02e603c4259858d21f629cc34f8f270d25443e87c817300fe13f42c78a6d01e212cc87790f3020605b478e87c709fe3dac2018497078529be1ca83f889fb13f4536810314de299c20f84ff1cbf436c3e344fd81e2418427e46bd898a0f9a27eca6d14de29c427e8a65084a299c2ef85bd087a397a27ec17309fa29b453780f11dd6299c20f86bd221b2054885ca2109fd) (ReplayFast.packedGroup 6 0x19dc50d52e78ca6286a972c1e323dd4b8e62b8ed6a03319dc80c52e1899a1b921d3c391080a0e9a96fc54f0a9a3eb23d4c7a90e5e05da96ec4cd21294b6e2e192cf25b3404c35c50d987924362898d13102dd204e4098334a5af0d9c96ad07302dd4b4e05883790fd94b4603c811502ad4b3e05a816ea59b0b0419952cb8a36009a964c77706cd4b1e1598366a58b0a9c1b352c3815e05ba960c2a906d54afe78f80b8944b28940bc4ead9d5a17f421884cb099a0fe424b86e28d7b16f4058842302de1c7c391879b102e1af24a3c405128d4af61e4832b07c94aee35192570d6d4ae615980cd247d4ade19f8d6ea56b182c21b52b3a02605ba958c6010c81226e06683c9113605ba957c2af06d51e66058879922e91ece38587b2a55b0f2455352a187924a8266fccb118d2037466f52ab96b63f9c56a5271849a3bf292fceb3025e0d4c938817d078e497a954c54f07094046808817aa54f12d421685049d23102c7484e5b819a0f2427683490d4605ec72d872708ea1e4a952c22106694a8e1bb83a4a543102c1f749bf883a0f244df4a1b895a286a94fc4b5072a10b41de529d8e0203d294dc4ad1e3e40f294cc77106d14a5e79f84548167108c05985c107cd401615b80f09d5b17f421890051d5a141272dc4ed1cb54a567be86e29cb70f24066840b218605dc23887930e4d042e0858e5aa52708bc6df52918ca60c1a947c3c90f421dac2388f90a51b010c93347158e2a3e0293cc51524f11ac6295852706ea1ac2878c0711275012e02590f0a51718c43715289810e3152943c047038d0ce60ce819f06714a160da830aa35b46b4182503d895a286c81e9226a50716a4115528183420694132527f836a09927f1c3b11fc549f62a785a70bb149ee2a881c6a4f3147c2ec5277819a0fba93ac99b06f2260290bc55504ae485a939c5190a4a1762938c4ed0b1d49be20384faa4db15440e4526b87aa1daa934c5b504d5499e2aa81c6a4cb1a9c366480389e20e5440152639d263e02923c5cd0a6110be2179246a4c305dc92fc0c3080149761fe8401072a10f292dc1a10605117e257845ea4b331740ac5257a0460d9a92ac4b5085a3d3a929c2ad054e24d2861c3c9019a05dc86183ee8d7b1af435c479d8f3a1fe2928c1b5042d145e11585170391493e1b98449093918a62e08628a20312042478158890f121c880524d8a923b5a925c05500720212924c43f0f25491e3008a6ea48b0c2c181864d05a13a3e06a8e8ea48721e443d80268a0f12d42168506835b07c40d641478256051a8e0c2312381472e17291caa2df08bc8b743cd86de0f323c7c36f0f1d1bde1b786f6a2c713cc8b1438b8aa60e2a89fc09b227d070601e81c0835f12dc82d4199833206ba3e7c0310f9d0bc60d382f0a44f12b49134e8586023a12920c2c1066e088413582ef04d146662f591990db13cce34f83511e6548fe512817a9007111c401523d9d6613b43518f4b08ea1daa8b1c44906e612fc342849c9e8f19ac3644e5b8cb23d1a72cd1631029344625684e11f5933f61ba85270a561124012802102ce1ac635884de98cf396470486151cb5318e67b8d1105aa33f23e1c20f038907ae0f58c670f86364c0f78c6291bb107444e440d88064524206840708322372206c8e1081a236a88dc37506e6446a633c1eb18ce36840ee8dcca2930dc41b99148a477411c8ee52398422486291bc4b108c148d609a8f78a4673efc74a8fe09c3b38740bc5231821e3c22917c66b245b12fc82d522b91820de446448df91e6237c1bc890aa45306d41824dc39b8617642d286e2a0ef108c83b522789c21182912c0af0162270a1c5c45d071543d62c190f49f0712947c150df896e1a1486f522389723b6a910c07f0b22087a7bbc4ff1eee05ea893d12709fd487e2a78ed6a43b17ec2fb8530a43716cc29847c183361f028d4c043235148662a59217808607128e9cee923a5485617e8696a427152c1099211807a0712900c20d2401483e1128026a41b0ee4042520b8ad20752903c05900aa0a72610d207184148264f3837913c1481e27984f5240b0d1c901c35506a627ba376c53b0dd948062b491ff80b207528fec59b044547ee2cb85c6a3f300ec042416182c21b728fbcee723d147d62c191f383a608628f8c4a715c1308661084f309ea0d72844c6a3211147be02891e4a3db024c111518d8b3e088a0d6c5370c32156c8c681aca3d718642ad857aa3d3014c8f251e780a6073a8f2c55f039d478e029855d039d47863e291dca3bf1a6434a857d1f0d477625084faa3b7411c27f51d98cfe12847f551d7947228d42038a32a3ab1ef439f51d3805e06aa8e8cee90445473e25c8508a39b12fc34c51cb85c236f28e4c0291cc9471e0178e64a38b3b1c1c4803f043d470e1d98ec6a383023c1114317863e0c5a8dfc6a306a63f443938f1d20063d340b7833504721aea71dc03923452c5620f8413084a2c526e1c5a30bb1347668e8dc305c238ea869c4b109ca434a8dec5e5080146ee1da8549007e0e2a44ec4a3113942c62a290b0a373129c20684fa813f03f404f8026a36f3dc423151b59956367c1208e02a367162434b51b18d2e05746c1c03f0a920ed41c44d7f8b52154412785dc9a9f360c6a7861f1afd44fe126913e98c3139476b40b78022007c05b4c578a9e154c36441eb83d6)) (q (ReplayFast.packedGroup 6 0x1fc7514deb8266044c7bc40a5a2c62362051c0a50b52028a6e9c6690d95051e3e687c91f96051a1b4c34f1e1e0da26d8c103143533866d88ce11bd6374c9b58e32a3a3166c945808f23a14ebe4e8837913ad4eb610a8156a75704d40c253a98586276a9d3c2b115e10a9692980f1054a0aac51d4c519916037462853a5a45622f28b8c13700b5365e11c8d96a2df068c0d2829c9fcb04cc7f25045868235227adc0df208a20726ddc3510d3e3d6c23e90249b3336648b8916f1bcd36666cf8dbb046636629d1ce311b7e076c6ee53a18c6a4e22717c13305a1343e0b281848f13343c3c48e2e9e8b10741bc8f448ceb174433a539f86363c4a9cec18f26d929ce25f8a72838309540e0528b8a7a09048e3507789c64a2a7c8c0b125664c523f8c5eb082e1a7c83b87f10dab1e847b38f9108f311e436a539b883e13fa72bc3e71cae1aea9bbd3770ac944ce0839132a7331a8c199502d897e40b29cbc5d51e8d445688a8366a72b3e0408182c12727194c1845391836a43d410c528ba51642b2841d083239d4e3e34f937ca71b09ac17d8268813f063c25c809f26694e2e1a792f6a5171a9c342928b1efe1b1a9c4cf290d5a13e204fc09f030d4e1e7c08653035d4e1630284f8a70712a488a935ea7030c6c1a386a31eea400c3b78fe88e2b1a8c38a50e18d460b0c38a4fcf8d0a43847e7537fa1ca1a8c7598fae8acb1b2c34986950aca30fa9bec3231eb13c3e787906aa03f041c194901e9de73bcc9bdc6f50e913ed69678fb50e3141d618d9074a6f30a0c0c64c5d89c2317481e53778cde4dd62a28692a6e70ad43a986f123d13b8e77187d2a4371a1437450f18892112c26984d5243529062c386ea92f325e40368a4092f343c44bc51ed8b3647b29b8c3dd07460dea9b7c3b107094db625c850c99a70b6c712859b046e1cc476083310446024c66946f98df2196a3bcc2e70ef147de8fb81b09c4b08dc3bc4dbd846e4daa6d4c401086d342600a800d01090b7e6848cfb1b7a0b7c6d44d099c4a342416e8d169c4b0b9c16d8e2499ab354466a80df192d4dae29e81b30e623b042cd87d2a6d318548fd53678c2647ea9b2c0f902211cfe39f874b000b073c0028222a6c713740c6536186b6182c06c84daa6bf0c8c7f44fa586463e927fbc4ab1fed4a260379288a00f1a941619006a6bb058c0c2535b80aa47e29acccef1e32354a407c7a11d66203a95eca1b1a22040c1bb92bd02d1443e0ad910f02ad350e6ba8d431ab5172611b85c89a1b343417082db1c3d343668982d51a194d5e07e8166a68f3c743e384fea34f469c0794d25a68e349204fc15f02b6015401d809ea597068496581c6a6ab00f49a9c54b038d4d46226844702454966259811724b14d3e32682ca82ef04bc0bb534d816236aa943c301250d46d620a84fe993b46d464e50278966409a9a5c4031c39206634f8351144a0d9c23e8818a5cf3c747a692e6a6931c6440692e782da3e0408192e6a61f1a1c34185311e4a4c3a28bc5fd1ce10b3691b867884570bbc125822b059a007428b4db383e2471a6cecd9d1b6607946c84d259a4a34a40fd8d2e99f333e416f8db4a36b4d248da823b19714d26120823d195532766dd8c9d23694d1e9a381f103da358a9a3cd4b03ea351a9a2c56f14cd4d0e3538f94863319fc18c534185724cfe90e8640a67b041c4034f4786763d1a99dc42109fd441e2749106a0d341a481b5275a4ea262a690cd211c7a0b846e3533981fa047299bc447089619e292ac59100fe49523b4c7c509fd0fc61e4840b019a02c40bb83f10e4e1cac3cb87070ed14cd609a818f031508ae007800d049608ac29282cca6670d3c8078f64a6630d340978a24a65f1a14408532d88da3cea649c0bd19254cae0848806a6531a9c30584f8a4c3049c24c9260a2770c6c1b045878b0e16047dc46f78dee44ea88ec2ad22394c9e3e38f4d2605498e2508454a2cb128c8b25033a06a40ca536c4e514d937161698dc4898310442605021825640827a2c4a31e8929ae2518a6a9e57101479550dda1ba1ba2313c5e50c4d47862c08690a17b11e436e509da4c6118a804c59107811ea624290bc88d7105484e91e087e303343d483f082f71b941a280cd082a05ec237846b20114c9618d8364a5934b243e85323882a13fc84e87c4a643162c349481990321db298fc69f06363d6298ec26b24f6099264ec23f19394c6e343869898f701c42bb8c7a948301bc52053198b021a6298bcfcd02894c5634f86b8a3331b6c23c9198a62301b49884fdd82523f721dfc58b077d4c4e88588229cd301cc7344eb98ca63ae2988c32502914c3e2c28692a13b3acc84e51238892448a986c42b09f54c2e213842b15c9496e0d3925aa61301dc75253078d46118c749ce930d714c16226844b05a14c0e35185bf8b7e1ae2980c07f1d49438e06690e2a54716d431250a387224a8a314c2ab0c5105ee3728345214605ea407c3c9019a203a7f2c48f026e3f9297fc1330226056297ec10908b10ede1a983b6a5f70044011811ca5f30cec94244c3867603c2233cfb308ce12bc7634425884a107c56e447f8722130c23f52f7a01a0d9297ac04702450e2e024838aa5e70aa41b352f18f7e1cfa88ad1150ee92f861a28be082fb04bc1a6817ca5df289c7d9500da01a1dba976c80506c94bae8278e6ea5d3) (ReplayFast.packedGroup 6 0x21544a281210636043c6894855829603c433590af20b60d1c4a989570e230acc368d00f20d50da679a80f1031e0c8c1b4847f126a021c0368c6a88ff19a42718f0686d303c419183691bf642b4078832302562154450889f14ee0acc2558ff715261c44368907708623d9c54a8a8b09d619fc23f8f6290ab04ac078832327d50da6150812b01e20c8c05e8369068e4a621b4d15b14e905f61b48aa107e203c40c8812f069a05f41598a2482fb03c40be933101e105f625c84e30a0a05f439291d482fb494c25c84e30a0a0fac0be909f151905f61f5843702fa226c53a417d819a05f439587a5137e4e7c87f8a5e870b138c64a436995420fc44e080f102960da44e480bd244a43fc4de831b19690da60c8814b01e20e84307811706d2271418d89c3017a48944de8379210e330c2c4838486d3064425c80f110ae21541b48a7f1399270655083f1138232840c8447b85660d3c23d83629943052c2c88a731cea1a4a64ac4b720f92a8679a83f0953b0d7454cc3471ae92a3e0ed8df88db31a9436c4a878ce2119253ec37727810fc654383f11532272e9fa933a92ab046423245dfa09e13fa2ddc46308de3d2a1d4c4b707510fc64aa89cb07e22a3c44d8a8687e30fc453e80f1150e02f420e80b1198e10c454e85df0566332c65885bb057e075c5508ccd0c2233241058211042a328c6508c451dce47ba550c60b05022a841a58cbe87e33bac4aa8191139603c425b8a87017a02c41f88a8f085a29bc92a850524a6132c65882831d110fc654380b108160fc46638433153925560788eeb031e25541918a87017a456a645c671143511ee7b387a10bd6105c8cc4343a80e0d0c23d8c8b1e6a3f147754c8b8fc6322c09a89c91386141c79a89ca991703c46458e3324a5322e719814b057e41121b4c9c905660da223dc3430972425ca0380bd068611ec7f680f11512270c1a08d6888f711ec54492231e2911ee0788cd109c61f8c64585df151a11eca048a8e88f7102c1f8c0cd05660fc423d8f0e9927342c6ab4c8d881216f434f93150bd61b544064c8b885a4db23dcc7b922e5141e2de8f908687501c07884b5281a0d0c4a58c9309c63b6c2838957129a02f42f582b30162322c64a82811919324e4a5860f0bbe25542de8c9312953fbe2f5867f0db51b6680786d886870d0c6684ee79dce47221a1d40d09c60d0c775cfef150d0d0e078860f09c6177c2708d871ade16f41a18a8302120acc67a8d5105fe3bac15f4c8d869e3232a06c7e31fde2a12a05c7b90d7150262de8c92a80f3fbc53a540582520fc2a01d0810f5e4f02a00cf670db94ffe9fc8692a6d74dac80b5125896e3fe4219858b1ed61384349849722493f6e2558fdaa7fb0e1c85a8156a7f7467424153458346068410c472581621c9473d52e18032007c06d916ea24b0eec9708553224917d624b86830be9200640093449fc71a4c08d8fe28f671ecc70c53f99d5e286c68880491fc53a860878ea0a7ef05b4782cf0502f14fd674a9174a7e7412c9f18726a7e30ee421e4d3b9022163415d930f0b9617dc3204d239a7607d469153398d0e15f434c52fb8d0e1a0c97d4e75893639d403f85ad1d494bee3248e4f0c8d39de7d081448eb71d6c73b4ecb89ca111c869866920c21a4c2b883710a92012497d84930d0e1a0c99c8531187e3b2a864c03b21914fbe04b8e62a7db139425886691f2d3e9e1918fa6a7d73e6c7d08ff0a7d3006c012813d249d4f9e095929986464a647fb4dd58d0a12ec2c386989b9337540f88dc888b3128c22c50eb8d0a486c87586e4a7cb1a149c491cca7c73c748ba53e186f23caa1c3c049070d1c2670c870906c14c460959310a173434c33484e518ae42e2891c021004a059c8914a8d950a226c54650078cfe04bc1a69006a7bf06447ae53dd86c23dbc8ee43c589ca1a9c1e24f7d8cc23df27e6cfcd1f494756542843115013b2e76586c69d4f137c3538ea6a1ab152486a4eb58aba15ec8ea8eb48cbb1acc32e47bb8f7617c2675c30f19d54f6e24391cc8df31be438750698aba014c83453d98aba014483453d78aba41a23e1c03d0f854f5611680bca7a70e8404151db8fbe1d1a75bc2ad20a1172629e8eb70b910d961b287711f963e920afc73d0fdd034e09a92d11c66057c0ad843700ea044c0694e8189623eca23ac0af23b511ce23a84731d0129be25a842d225629ba23bc81d0e4e1a9423b8f4a86fb150c1be86078c0e0662032c06b00c9201e0848349100d426e84d849ca7a30e4420883f2a79f185430f8c2ca79b042484053cb86a226a28bdc2c1207306d41844143a072050a86ed17b21b94f2605884e1095a45d438e8fcb028a040c62e929b18814f1e01c8083002b005405c53c5821205aa9e1c6851dd94f060588e90822f12e427185050cd2434c8308117277f3f8c34953bd9d6605e29ddc16d27731c6478e8f670f8e1b5c2368462a76f39e47a353b580f20572813c671204d4ece0819016a7630b4418451a7a34e13fa841c135031e420a44dc0b10816226a9b5c80f0e314a667e592988e131c243ba52e189760f0a04fc135013d4a1e2aa92868fa71a149708eaa800b157c2cf80048a231ce47608eb50a221f4a248c491090a1264245916b042a0ebc2c95069839e47542bc4f0f879241a41f74ea386b6036437584d909ba100424c818c9c67)))) (q (q (q (ReplayFast.packedGroup 6 0x49e306865b024e0604206884310d211cc48a8769121e4cbc44883211e2511ce35283c909d211ca434c12711cd1da62958349004a04bc8728a5d273e3c4c1688a250e4e245445b832105523c747a6922f1122228c48981b502da3e0408193928e231a1496e460d824e060420683470c1a1c4447a8769122a1a9447384e9079245d438c8f670ed63d9421f88f8906f19647a8476991ea063c79a8769106e3cd40098021107620fe47788eb1ea23d643298321215e221a41dc4e9079245d405880b90e322e143b5483786e2004c010892111ee3d7447980b911be02c464747698d4a1a8c49147119086211c47b883d107620dc41f917506f21c7c3cd93c08c1b060430682b325ae02c441d460d8c1e049c20685270a4623d430687690e222452418c825105f1ddc9634769831e3cd409a88f50ed2248c3518f79020605b46c48f1d0e461dbc40b83670c2a1ae23b4c18f0bd6362232dc127030210341ba8449004a00842918873105213bc1a3865b10ee1da4271816722463a9c353882f10fd1da6206812703021da4414482f86ba17ac7294769803600840098025248621cc1a3865b10ee1da4437843f0d4620bc8b98868905f13a4406876b079221a23b4c371244e344408c865321c2217232dc025004213bc1b8844911ee21a44338167016205bc38f879b27820de443790d3244e3d74270814d22c61ac2093c40d0ed220bc32d8371024e21ec869886f1cde1f147b3883110ee222443f8fb7245e0d1442e831b1ee522261a58fee906341b4835887e824f10343b4882f0cb6423c4189163024e3d2c75987c5116520c61a484f706e2248c86988fc8cb720c4097865a906320c48da909310fd20c634291b50f8e3d344aa465b8d460d248128f4b144a1c9c75990031e9a1f147d78333066a1ae47c08e6f09fe192c16c859b046614e4203865b1dba171a417c76903021034414904f2372225c27f47698302103444488f50ed2419442447698d4623d42958025068e0b443b491b708c60c6c19087c50f8e1f44418882d0ec63c747a68777066a05bc0b686b706ce08c40818653207220ba44bc8370806104c8a488468ed311a4351883b080e441c3b44889830210341b88889112e213c1a58f570ca641ac8c3881d093e128478e88fb107d225e351852b004a12fc16891b50f8a1f1c3e88f671e3a3d343bb86b90d6e41ac32989091216444445c834702de05b47f48367047e040c19088a9061206d444b490986e223ee513846491132224491906b10462884459d1b508192226206837121a62a0447d86a520d645e47ac882311660c84510888909fe43fc4844a81868e39bc3e287c70fa23d9c78e877720d63fa482b8367064222e444b90ff05662482481c3711206434c48c49c39f423fda47bc433229111de274879308e249da0c0c18111ed11ce1a5847708e61e4a484c413120523f648a8f7b121523de47b8fa71fb223ee1b8890b21a6248a47cc37111f923de7d386a311ee4e3c9c1891491ef04fc41e937d1215060609f818111f223ec43d88f70f8e1f34439883d1df221ba47bc3711e3a3d347cd816d1f0223dc43748fb89e604fc1b88013004a1a9c869912310de047c2718109032633d247cc371069223e447d8807135223f648990d3120123ee34284f3027e12dc9f448f99f3a1c9c7a69387069226a47ce87271e9a3c741b88f9b02da3e0448088f78206194c761486b80de10ec63c41819f4e21ac34288f711f20c8c1a38fe90eda1dbc3b18f1d1e9a060448486a3273205bc7f08f81066a1ae4163808f0472166c29c87fd8cb6454c3fe41819f6e060479a48f790d64e0c48048c585860d1c70d486b8d0a12c4279924f06e2434c09f8013004a3c0408e833f08c213346b781810dc920f61b88013004a489c688867102391036462840d107a21ac4e18323201a3fa2085c4a5021522c62588a8690d723dc206883d27062312206c40d10d622c452e88fc881b22c447e88c5069e103447b818f097204d42778f3511f6493c33d907b14ef207478e8eee916322c447ac13522c522c620688f7118a0dc443588b111ea3c6c91348b1918a21ac73d87271e9a48c44588685245e23ec4aacf891cd9103625f8a7710d613d409a9163249e23f433d840d118a0d3c1b890d311f63cec98f865312aa22c253bc8c506e24e7c1a688b11ef623d453ac67112ab12cc4aa49c199ee318c16b82db1b6923e627784b7249d23861099354881b13dc20690931381103620688f9083e238252fd0910e3127162518d8493870dc40818109244e23d24e0c8f523ba23da268c4d509a21272380c0cd0e0240da4dfc5d3248d26f62718504929b410470c47bf8f7e1d2a4a2c4b70d2122862cd91c0913f037c6724475885611d23c2c3c90ed61c648ba43ef81be30f21d3c39106f20f241d3878507dd215e2558379016204243f647d78fae0dc4869485588c611b483d47d7896242e20cdc19b0abe1f5a36ac1ed1b9d0fc62f586d486d3009c39e8d0e82fb0fc41b4817c88ff036421b43699e6a063c1b4909f215a10b423f80f1064602f442a8cb520ca413242ac3231fd204ac191876f0ee23c743cb8fcb1fe2215423d8a93150a29f4869485595162a049d9906088ff02f407889531296253415980b1196241944ab834f0bd632fc1408ccc86d33cd40c784b706d2052c23f894f01e2) (ReplayFast.packedGroup 6 0x4e341778b6d16e2114c379419b80d22f6c157854b036a03a4118844716fa0f8c541845316da3b645ba406997b608c4157853f06da023c0d08447091e1204667806903ae081c0da83df0336040c229815d129e0c8c078419b840e075c5ed8231011e066c17d8ba716da1cec5cc419b840e075c5ed8231011e303c2cf918d0e961dec5b68b6f05ea066c3258b708ef708c4047873b17910f7e5b98bff0e762f1a034c2af0342333c5ed806904620f7c32ec0e916e90f7e17d8261173e2db40fc893480d308c4018836d011e111c24784810206114c0ae83df05de09844a7893500d20cb40784069833a2dcc5f18bff00d203e49bd918c87bf040c240848f02ba111c5fb8b75195207e449d42af8a7e2f6c04782d30342484c109822d055e1f3c6678b9b08a61dec1ef8c0f181246341dc86391aea1d1c93c87ff0cb91dee04780350ef63b048c68c0e97371f3c157853f06da2e6c1ef9213045a084c5ed808f033a2f742cf918d0e8e2e8460482f507722f9c6ba864b0ab21f52614c291014d2f760d08ccf181d2e6e3e79213055e084c0188bdb011e0684667822d0a7e0db42a5819d089611245d08c0f05ea167c5f382230c961d1c3be87d506f615641d089bf0b251f3e1579213045a2f6c3e78bf717420bd45f39201061e2f223e7cc0d08a6023c3e7877b1d8247f2157c2132426111c12a82fb05de098490082af17c62fbc5ce8bc517ba0f8c22981e1148d0abe90082af08a62e7c1878b98855f484c116821317b6023c2238c29148e2bb43798b9b174a0abc3764c2987be0f8c6148bfd077236746d0c30f17a53676109854b0342112c22485690a62164c2fb90f08de714fc01a877b0de63b048fe8bfc9b3712046c9c48d24293646223844d25e9363e01f921e9b1314dc0ef855d0af535f61d080869aeb151431c8592999f158c6674d6988a60f8c5414ccf889611242a28cce9aa71234240869699532e840a08b74993f157c8f492f10be132667018cab0472379a117c22f047608fc1188d9a845f326464f822f19513266119823d19312ef611d823f1779353e76392871f59115625184549a9b109c2158b1a9a97128c8004d17897a01fc7a74b19884610ac58c4cfb89960fe23c4c789239633ec1718d169a172b9c1bc8b048e77167c8f7873b044533e674984fa91fb0aac47e46378c6e45fa542c421269900de01b8a8499ef0c6c803437d806e0df2668c4a5279931762568c5c999b14ec9b84cc9847636ca1bfc54306fd32d611991ec928b1a144a24ca3894a4bf2650c2572471325613191a8990f446c0524c83814a40ca640c41721c5318e274928e987b102c8614a6d896629b2314c4230c511ac622486b09543138494d4a9585f6011c08e437f806e0dfa549d14521c92a3e3cc84c525b245d2546d06102062a2e09793f6950f04244b34a858a86460c0cc4a818a7a39920fac1f5150236740f081e91b4107d65428dc903da07d46e64a859b22363c0fd8d92950307640ef8a8e938305bc0578a82937b14f48e444779a9e11dc30a86191af911de6a686111a950b6e16d847692ab0e841cf49238c163a8a48ac35b0c16036486e49138c1604d41ad80d91d46063424b907892170d4c99e416b815a04340b54909820605c2285c4e30a1626f425c819091fb02bc07948fb80de3112230cfad0602118247bc9470f4623ae1e484e9249105861ac867f02c2412a473d04b0e4e237e78e905691b70c8c8178fa4916f0d6c3e948b3864611ea454c013004202e23e5c7cb23b91da625389470f421da2451c57720e1225e191914a910f12a47e6486b85664cc2427d173081a20542348a21234920ee1a392d68f7305b439188171f01103635184e907921ee20bdcdef1c0a08cc7244177a44e3a14688412780de225c25d88bc814b049c052884f110e20d420684151f7e1f1475990e510ca3e642068127110e029441a817b11aa10540bb8013003620ec25d808310d622f241dcfbf0f8e3d3478e883a912f0dc41b9806300de402445e417b82ee049c466884f024e103473885e50d4e1a140bd906510c922260579046909f221c2068415014a049c41a8fbf0f8a3d9c0bb906b109d221e09381771199060606686a5082e0602434c0631d2d213e4278915082a3efc91987c711723c740b6837102060424458890a907f270467b82d905ba33e241dc37102da3e0408181090ca6119446447698f8a49ba32dc4cd09f1131e6f0830f1c690296093840d02ee131c4328135014a233420a860da62641aa263c8cd06a64c8a23bc2e11aa511ce14086e482ef049c2068473002600840bb8865026a063c05286a5107623020bbc4ef09d20dc40ba80cd02ee1cbc23b88d521a6138c89188c90d3a10fc26383c9118111de06681770e561e9439386a311820f24205847688e7049c20688c1107a232421f88350212009429582d10026047c2748021079202e420580b110ae405c6438c81190622f438c871f0a020b0c7fc876b0f3622b43cc88d10d4602cc2da88d51e8e03c20c0c72f104a1cac3d285eb06ae42f41f941278302049c306865b081a226c477812f09de138c891901d0d4e23ca0c0c127096e13bc306865b030211cc9f486851f8a213a239c1270c1a196c2068e5b025e1a8c359834908e64ae447544738c1e23dc46d80cd14e2104441f872b11e61c1c997911d110d)) (q (ReplayFast.packedGroup 6 0x2e52017c04d05a6066c0a0802f03c608ac0d587370fd630dc17a853d05a6111c6188c3b035a0abc1d08c27216a03a45c142f5888e30ec61b853d0c2a165c15785c7184e0f842a4936f185508ae0a08bc283c7050411d8bc2828301340038bdb091612340a081e305ee0bec11582f485f70bdc0f18141033601340038bdb0916123411582fa85ef078c0a0819b009a001c5ed82f7126a093c17dc447181a303c60593cf0ab614cc2bc87dd0f6e0abc2ac42f7845a0bd42a881c5007a197217ac23f181908ae8c8830c83c712046c981418336001c5ed844b091e12040f1836d182a092c11582fd2426057417a823f126a081c0a080e916d905060a08beb17f20c3c5e64141888e0f8c541894b08a60cc40a08b7e85eb1204247815d06da111c5d28b7d184a2fbc61a8bfd08a6050449d82071b41078e2a5800717b60c3412781e30afe0714006928283c7001c6bf8bda8337066c0ec81e1176a066c0f281e303c2001c5ed8b7317ee092c9098bfa8337066c5ec42af8c2a165c1f185c68337001c5ed819b055e0a1c17a81ef2402037c5b542f5850e0bd2157c19b055e07b40f88bfa855f2eec0fd8bb48337075c17d91ff000e2f6c17d830d03ae0f7c1578b7516fa2dfc125823f1d7a066c5bc42af87be001c5ed82fb061a0bdc0eb848f090207e45fb824b1d7a30040ae8bfd17f208fc15743df85fa2dd40fc8bf686db111c025430d834a112c22485a90aa214c217dc56905f607e40fe8bfa85f715a417d8b7b03f62dca17dc51503ae001c5ed81a50892113401e8059241e071217bc00717b60a1c06f8b88836707948f1404d9806001c5ed828d000e2f6c02681b308960c3c1898c0504562fa20d9c28917b101362269245089611349d8800717b60134147822d0b5e069415082d305e6029c0d981f505ea2f6c0d285af014e0a3c1ef87310e720bdc17d8bc523c62fb217dc30f061a0a345e542f7971e0c3c5c641b3800e0a245ed404d800e2f6c2d781a503664c141848289014e0a840268bbd08961124361854d243a176a0d9c00717b616bc0d282a106160a24053804d04762eda053c44b08924312026c21903ea24d2003c04d05a6305417780071786300c11883df0e623b044508c36805f00bc0168b96800f013460a82f3034e001c24684810de501a63a987df0af101360268bf4800f0134118808f05a6111c24780a7036601a417782fd17e22e745e28be317e6167c8c6802d0abe07843a3873b1dc61bc43868b71171e0c4c8f28be9000e2ea40c18191027e04442298beb1d8a46ec980836d126901a60268be70366029c17b8231011e08842238bc9181e30445fb81e105f61cec6058b7500d246ec60343319802114c5fc41b3814e0b4c02693050462023c5f88bc5176646340ec91d2814f0134118808f05a6029c5d08b9d174e2e7c177918d09a62e5a053c04d036608c404782d3014e0cc429a82f3187230042878bc08a6b08c40478c0f17ee2edc287d18d09a73ba41ef433185ee0bbc60840a7809a06cc11084470662029c1778c0b00d21562053c331005a08c404782d309a646343a387350a1e029c5da450f84620b4c1ef8bc289a7068c118808f089611245ff8bbf185a0f7c2b487311d82088c2ca859b0a62151461943318ca61234240903e85f714d46078bf7231a476c17d41b38462023c11082d317e22f9c8c687470e6a1f7c5f183df17660bf45f9833117da156c29a81b286630bf45f981a30ad2081c2a5806921e22fac1308ebc85f7156c0d9c1fb1dbd029e2a081b2809b013405381a9058208c404782d3173e0c241ef87311d8246345d3830f1732068c2b684d323fa2e92026c0a7005e08c4047819d05a603e417d8331231a1d1c3a48735035606cc0eb81f103b2143c37a804d178e482c5fd433185f62ffc19880df183e0a5c5ca42fb814e06a419882c10462023c169844b0892123424083df06121cc4760918d05f6068c8fe82230b2a14fc1498c330a9a14c42b486988a7f068c60e8c1b0ada134e22584491c9d0bee0478231231a0c3c5ea8bcb01be0a5c5c640a79806029c17d830f17610bee053833117720a4417ac0df1715029e17a82fb0662134c61d82210152029c02c829301ba2dda269c2f505f60cc4269829505223072269c33117260a4c5c842fb98060bd418781a1091a12045ea82fb0ca6134c3798bd289a7088422384d30c42187c5e78bd100d22f341d88ec489a7111c26942f598060bd41878bd889a71bb40258bcc86db06fc2f281a10442122c2468573182a098487842f5811e08c48c687490bca0cc417a81bf037a0db42b48d9b18290db60d0808f0442067405484d709a61124223844d21e2098490f8ba1180a301c01680f906da1bd40268c29004d0bd63e7808f046246343a487470b3e24d475e81fb03f214fc9098b7505fa0bd45bf453f811e06745d18c0b184600b407c82fd0a7e30ba3e7c207040a354c17e865c8ab3012c603453f8c960db429f86f50faa15643fb477b89aa123437146f3999e1a5a053c1a309ae134c224844d0ada0a540ea80a721d10f7e01781ed03550bee5e48bd705fa2ec217ac653091a120434a42af888e114c4a78a8302820f8c5fe419b888e2df46b48b6c80d30abc2a58bdb088e0a841188069033603a45be83e305ea0714541804708a62db217acb7d07c602a45ed808f04d6) (ReplayFast.packedGroup 6 0x199627286a90cca1b2a5cec601014a48725cdc0110046047c92d4b9989d20f24352876a972f19ac7a44b95846232ea5c9cc9917262e541188cb8972b37b45c9c23f0466329a5c8c2e51a612e3e0088023024505c674d8170971b12fc99c8f25261e39b25c5c0170016048a09dc73d02752b3e5bc93568837106c1bc83e8846b423c567422f845e08d25c4c0d901492e0e78e92c296ff00f490984830d2508d611a8b7f0482365a5bfcc9b046e32920f1cd0d03c633fa5bed0f920ad07d62b7916b03e92dee70b824119612de60068d0696ef34845bb82e305ca33fa5bbcd1305ce36da409c81321c92dd632f86670b1a4cfa5b9d18f18f12dc61508da7047a08ec6654b6f96de348c69b4b6f96de358c0ed8d2e96df077c0f48d2896db00748d749259a5a358416a8d589123133c0cd488d8d0a014c3724853826e4c22289c5390a2503e607c89b510a322444dd888d124a1a8c4298851135a02844d5880b136e26c4532d173145b107c88640a1868e3dd405093249123139c351867f06aa41ec306918727722074234816f0f260f5c4d8488da26612a409589ab111a44844dd488d89521a1477f89b302123e6c7c1871d1e3a194c7e58f3f0f8e1a540a2908109f612ec1d189ae8a7f0b04088d003273103e63598f55145a2db41a0822d01f222344488a391cf61cbc4128f6514ae1a144358a53101624f484a8807099a294429f84b10ce23dac77840f99f8a04bc1a993f7020603e44428883147e1a140888a3b101624dc84a932b099a2992088d0e50e4e3d348b98a3281f304bc1a993f721ca1c9c801939901f23c740b7802d0d460cd475987c51e9a4e0c7d784ff1ef63e0435c83e1022214e42cd870f8b8e1fac3874b6d96da28b25b5c3531cf61c9c801939905823d34784810316d52db609786a306a643949fb87270206400c7a6833305822daa532ca37096229925b5d2911f0128b67aa8a2b145243943518353211e3acc5178faf0d0a014c84a8a2c929f0fe41fd85e5018642ac36e464f85964d3c3278e6c9297042480d8ff08d433dfc3ae45998d42166435c48c5884247740878e5e914f0574877815690b71f1c99d4235845e368c6f48235195d215639091748fff3d9c51088548fef4b541b047cfa1524b0a3e5c31b11891e2616a82d91b8d1e161a492ec8ebb12ec3428f2c8eb312342d58fc88deb344475f8a1a8de710c481846e1831e48d236fc10f20ae3a6c8b2465d897e1d721bdc61123f500c629d803106f5192e30890be8bd3023c0ee82350e75176e2a582110b25167e9a381688b2b38ec638457f8d5a1abc7c58ffc8adb4acc7c0456b8346069414d45598e3211bc9de43f78016431a0f1cdb705ae36b20d6c41f1cb245ca029c1e300a5067e94381ac80a7067c02984cd07ee066c4e790e50e4e3c748ba8aa487ef1a9c19f8d6f07ee0d6c0ca43f780a6067c55588ab115a12fc34284dd09aa1334279921b0bca156409a818d093a030c1fb838f0ad63b3c5538fb9219e105455487cb07e5156602986a7067e464c4e7453589423612287c5bd1611067e0f1819f00a625642878aab1f3e2aa4258822b84564602287c05312b21a1425b850f1552229c7c1450f896e13347558053115622b434286ad0a1e06441ad85348aa3043c083896e8a83003485d453f8962143a29acf8b2435143e269866d0d2109ce3058a6e833f09cc02986a7033e27b2269c5490a8e3eb20cfc19f0d3a3d4a139c27306610d0e1b89163029a48da139c34304e61b840cf80530d4e1374585897509a627b409a818d0d4e235446986df0d5a1abc26a84cd09e612fc24e856b1d9e0fdc2988587219e2bf43488b05082a194c75044d3833e1a9c19f86e10d5a0b2c896427384e61a9c1a1805316150d0e35386e100a6234c46a90de84e744cc0cfc0530d4e2aba04ac19f09ce3c748018f4d0f264b0c8ba83350d6e1ae41b7859d012a088c32585390e8e1d243a587d5079a1fac2f485c680a7014c353833f0685066e0c791ce80a70d1c26980530d4e0cfc35682cb1c4e3c4c9988e7b061e1c9c6ee8f1d0522227c0b740538d4e0cfc35682cb03c60d1c2698e27033e066c7258c1718261a7442d82c50a1e14d44ed82b31c0a4b5c13c827304fe02b405780ab1bba37bc67280531de514d675689d50f0a274a287c6a70a1b0cfc0ca8d6e89a71a9c19f8e408893184c30d92570d710f7e0cb8d6e86870d6c1a38e4086630d6c90d430d832635ba17dc685096e06bc2a3869885ef0b5c68c42f582da1d649cc42cd8cda286a157c69711c21e22128c135031e061a115c69d099a3c747a6816d19661ada0f1c6ad05961a9c19f8f8e835b3b442aa82cc8357011c9a9419b8dc23902065d16b073d02863b1876c811b023432984bf01961a1405083431d5614341d084cd0dc6425495a40a182fa063c0508141868e4aea050d253265e02848a28e7a8197032c0a0818f139a39ec3938f1d22ea2a220a0c0cb017a413464b40cb811a194c7a8817c811b023449a832102fa1acc1a08e30811b02340d790af02fa032c99893331399032e0508fc505662a7a050c2b3139102360d790af02fa1acc25f8135031e3a0c7bc8103068202346a48d5d0412085469c86970d0646ac1878d54811b0acc7e38a9e809b023406581050de900be0c18194800f30540038bdb005e094494180a101be))) (q (q (ReplayFast.packedGroup 6 0x4f440558ddf0e7603d24c3d3910d2e074c7c3462b922623d491786850bca182430282b3068e12fc41d836701621dbc3b98f4d0fea18ac34b86531f0e3e04488462b8aea18ac20b8b328fc312fc7c386971dda43d41b3844b0ede127478e839f02da040c88446ed89424bac5f444558dda11523d8ca0f16c60d2473d8b6b1e260c84393834114a61d5678e90031e9a2f8a175c2c30fc20bac3aa846f08da1d6a1b1ceb306420d8a1b5c10f063640341b546e594224e044ec458781f226e20c4c1891f4e263c1a38587125e3f4439393e3130d161e42388450d0a0d6c8328923111a1ba4372857f0bca19bc4a285870f61263e4c781911d56133427c87d305020acc6a8498f86b6419444686850dd20acc169898f068e04347208e07068209dc141827d04ba09546f88ce71bc639446de8dc0931f0d1c68d8bf31c81236e08484a511b506267d38189131d290634284bb14821a5a4c7c98f0942118c3e287d11d661ddc73d8fb1056624ba4c7c92d10d626724bed05720e644ea47bc3231acd0626342819706b61b94374918509ba1ab40c482d1051e065c6a148db8566236a3d8c98f12fa268c4c386a311ed11663d8845897e70bfc0d74bf18cd64be25f7c321255d2fb61a38bd897d704242528fcc912f04ac44b4be9942a36144ed4be78cd606ba1b2c32306c92f8e0da8bd897bb066c267825097b34e649ca816c97af02c43fb414982560c8c0a4871317ab3c748ba8186929b4b3c20e894c928f0d2496b48a3a7e6061a3cec947030d18a6314879d01651ff69f1881c8f1b1a8c1a386fd1fd202843b6876f0ec63c747a69399066a05bc7c086b9058e166c04785b90ff91bf69819023258101ce45180730dfa1e32592c41f08322c925e9d1a104cd216e78e885a8223044440e4bd1830e02c40b787191e3a419c3e3933b140d2f3e4e5818692f3107c8934407880e10245ab401592f2457a005c00b00292f362058c62969f02c45a74bcb8d0a42c46e14bc9a4ba10e25e3c6bd030d2f1634986830cf105ce0668391082205ca5e1c9991f8a266a5e0c307208609aa5dfca5d16b52ef68bc8aca969f297c0b74b3f94be4b0a07bc169208203da59ec86d21be283259dc5bf20264b0a59cce311a320bdc17282cf1c992cc682a930c962f461439e818a8e1f02bc15392d68a7314e419a83330b361c3c9b245bb869220141b385bb02de03b406f8f768b771c6478e8eb30f8e16ea576ca09141a2b36215860c957b49041844a99a0de4e0c5834a83a59a0c1a523c6a50d462d824fcc2c12731257e4cd908b12bd270615992c922c1260e02984f891cb2d3c2c88d1691c721b4437880a9167442c3ba4765a73e2b32281c4010149119e78e8f4d02de1ae4054926886630c8c1a78fa8864f02f40578cba830f2bb40c387651671061e1938b3d030e260c5768331271e2cfa198c33115da2a64233835b13f10cc6576818713060c8c1938b3d08ce27e4471818713062bb49c78b3f11662cec15984031fe61dcc3fa85030c561794198450391662cec5768ff30ede3d342ba818713060c9c59e8aed271e2cfc47185030d0a3e2434848e3a14e22cc59d8aed08ce27e4159818713060c9c59e938f167e133426788e31c1e0d6c37286e709364de2471c18713062bb423389f9064e2cf49c78b3f11662cec20b93611661061e4598b3b15da119c4fc819b099e063c09a8187030a0acc13f8d509167119c4fc8327167a22cc0c78aed13064e3c59f84671f3227e2459c7e3162e22cc4c1928900de075c62a93c7216a325c6bc80af06fe2a0c69982bd007a433466a48b388ce27e40cd84cf04a22bb4459835b167d22ce1938b3d0d3e3d447ac8653064242bc523446788ce2bb2193c3271306238c59f84e315da0d3c4728b3b11660acc59893e7254e2c5a472caed064e260c0958323213e2c5c2558ff720421c4c55e8f1d272e2702193caed064e41fc4fc48e395da0c9c83289f88f0b0c6c1a391b71fd211bc236875b0ed91d9627b83470eca3f4c59f476596720c9c4fc86851f32248c59d8b31082613fc15992c8864f119c59c8327211e2cfa193c76513060c9c59e922f273e2af23b2c327167a119c59c876513510c9e1938b3b08ce2ce41a6937e864f2ef44c1932f148e238c472880b157a0c9c233878516712ef62338b3909523e74388ceb30f8a118a233c4671676297459f8bbd096e05d4388907c977b119c59d88e511c62ef459f8e7b0e561cbc38388251eca2cf4856909f080610c458b8b31019a447469d8a46977b119c59d88e511c63ab4997880b1662291c55e888d019a0ab419383452021119e52e8b3f1cf63acc3b6834d0d0a12dc47288e3273e417c55e8a47035e1a6417d86630b063ee49c290f488c3119c76384609777467486848a3895601cc4514467a33a353c93384668c0f12e40c7813502b10dfe303837e9773010c9a94bb59e4a1b225d9cf251f2d2ec618d831f126d1e263c48e1f1b5a0b8c7144b9583b224d217bc2f71c4d1e263c48db705ba38f23c1d26d09061b2236ace05172a37ba0eccbb10f06480436a8dfb03b2375a36ac1db0da92ec66db8da503f2078462f92011b292ea649a8ba78f0636dc6d281f918bd1e0e3c18c6b03da31a23c1c1f30f052e966f792931c092e8e1b9837507f20292500c48519211da62f289f10ed228025d0cb9d0c81) (ReplayFast.packedGroup 6 0x1dbc7a6876d0ec61a8c95d83350d72195c2cd91549003128c96947e1836a1ec639384dd9e3a400c26e47a785464142373c34d0e1d18d621080b124750d7e720835f1c6111ae08a93b483170d6c0c59185014a04ea0c5c35b1246036424d818a83131ba4373849b26c5050632992970e390186030814108d6420c0c48558852300e468480b883133ab4052932f0d0a202c89291cd0032007c00881a1034a062406d829109f213348b7863f214d0a4631a829088d701840a0846b0ab102de0d281a1029602dc117471184ce2ee413546ed802e04cc533465b84ce4a34135446b88d61a1473684bf265e47347b58175212a136432d880b00223c2408186e5832a443a32dc3730026029464385fd032a18e431f911f0802443c14582ff0602099c6cc8b9488d74cbc91786851ed63e642c3865b08d6202a32dc01b0026219c0ca808500e20c84629446b90e20d1c3044291817202141178269175105060308141096e1a147cc92dd20f9062631c862f0cb6429a0a0c0610ab205043428061212a1ab4403818905221b94140812f0d0a447c23583452696321a372c1971acd0a463428f6b212a13640cb858d0d3212142ff911f0576191c6b782fd043210d414884008313113c8578189105a210c1a6860986423dca175c573021e0baa2b9c31b12c11566029902a88d71a147b5897b0ca63e0c0ba8193223e0d142358281025e1c440bc446b8d0a447c1a286630cd635741a082fd05723dcc420893d1e5234920c4c189228d05060a0806088ab006400880830f4d0bd67d3899e85030c8449e4189834e004401181a1023e0c220a0cf9905ea225c4148685223e3e6417a90990942050484a86af0d3a17fc9c48189090a0a0434942f59f4e24b2140c1410ca63e1c2b982790c82191c2da84031f0624b467c893083133e645118141904e4e0c4384061831201840a0828105ea1a1402986e30c1648c4563889b15810bd6140908313b6043c43b8875111a0d1426a93a905ea2852140c281035e198c32982fb245e12fc1a68e7b0e4e3c7474f8f4d22ea05bc26384f90d3a11ac5378b471636204c22a86ba88d739ec3938f1d22ea23a405282fb069a04bc73d87271e3a45d426384f9099a141420186af02de3acc3b6872914f2400c34286990aea43d46ea855906c211ac1908a4f14864e6425183110981156615680e9149e290c2519070898f23a40654281a10621dc43a8685097e1a642ba81af0cc6194c17d8f8b09f21abc6ea90f513e626dc0388f4513f505060c480610282156484184f300a6138c89182b3111a0d1434286e3052e0a4c140860b09aa18240d382b3111a0d140d78653098e22bc066901119ae0c3c66d460992fa21622acc141067e0acc446868500a61b8c1408e0489ab3f3c0d744c7a0ae15648294141856606bc331922f21064cc40a0446ba2ea0d841908a4a82830acc0d786530d0a12fc34c82fb09e6050443c887b019613e426684d50d5e3ee46ea8eab21ea45ac4fa89b9029e0c840388c6a8197182c0528f8a80c3062403086e50196065426386091f6e39c41a2860b08d6276c9d4810f06364d62235d23108d62b1a304c0cb0dd9131e0c480610dca032c25084c7055a0a9c304473b9f7213e2304d22f08c61f143e38eb30ec63c747a6856f9cf628544e489b7075b06d45f640cb81961a14279906512260d6c19f8135097e0eb43c28ad6875b128423187c71e9a36145638415068e3e0471f8c050ca610ec1d686968ad7040c05483f38b6a2af2065c4a108c61f443bb8fb10f8e3c743e287a10ec60d6c48988f5026a12fc34284f305420ab40b6816f068e040c076800701be057424e917107e61bac2b580cb0d3a1abc7c383350ade088414d43f3871e179430483f3073e4c0452746fd868e2702372c0610c570acc25084c788c61f443bb8fb080c3062403084c715a218ac9188a0e8c572b44087906516c619643dc44dd9e9a2f62263d22f0f620e5e9178b63121a243c25f8685026a244c1ad8347072e0a8426386eb09ba4aec0c6865301ae032a263c39705420d1c1ad8913026a0b4c486890f0d0a13cc304860504fa09dc14187e114a60afc190822d107638ac056825d04aa33821cbc34706b648bc486890f097e1a142638df71bfa0c841a0839714a5131e1ad890d121e12fc34282ad054e294c54b8397898e1bac35786ad072d131e4898135097e1a1427986090c0a3e1c1cb8eed0896200424e925100ea0e7a030c18900c2131c0ca82b30c563edc7388293050234d43278d47061e3512315c2b326621b92263c35b11190d8e190831b145501860c48061032a48bc31582b3098e284452a834906c639ea263c0f926620c845f786fd1a8e35743b6876f138e0954263462b83120184159922f0c564cc4508462ba6620d1c3518b3b06ce271c268c76d0ede06d4263c7631e3a11267a68bec81971a1437584d109aa13cc0654397a1ea0adc4c3406186b6244c91788f5026a12fc34284f30c561bac26a869d09ba1abc35684d1031a030c1cb82b300c20d1c1b3876d0ede1dcc3b18f1d0e0e0ccc0b684c7020643cc03180f5082e11245aa40cb8d2e2904065439785660d1c1b3876d0ede1d8c78e8f4d072e06845f68910872f075c87a86970ca63e1c2b7839708760d9c3b6876f0ee61d8c3d08f1d1e9a1c1c35b8b55165620ec19a92c3082e)) (q (ReplayFast.packedGroup 6 0x804118c0b504610bd6329866b12223cc2118c2a30fed042e03082310652042c17a432986720ca44d343399f3e26845b3838d15a908c6030823082631bbc3ea813107261e42118c23105ea0d3c34f8f51271e3d943298f59103a208c78e90031e9a288473782810287050c5ec81b5068108c64bd8fa713421a8c1a384a108c63dcc88a87c50f8e08043b18f1d1e9a0cd40b78bd9046206d44ab432992ce14d44d0410b821622bc1a7867f271e219c4b0846f1fd5042e08589a716ce2b6c162c3291011042e085853510ce04ac4b3410b95aa2684421810a84b7126c2448f510ca61a5a100c3230642250a0a1c6a50696050c0b6408d8cfe4462004c00904b6023403082c520fe080419c88af14ba276a19cca1724622b62100d07f0cd60d741a383390d66390419d817d054e080219cc65d0d061a1c83f86b31242247450b93b70dce05f2162c08d00c20b1419c88af069e0d944b14339934a2b64252812b203d0b16046825b00120184487834f0cd6138c25b86b306ca211c422832d06764ddc7a3425b811a018412d882d20d620749f18b4084b72d9431a8b4883ff1c9456241a99f3645d44c5408d856600243598061011a06a483f81ff058a0acc1ae8347075a381c720822d04b6095412e8247197e370472883391be10b16159834712fa4cc44ef41ffa0fe0d1c1ae86b306ce39043b7833b1e3a4b0c0be41a980c206a415986fd107602c45a2414382062a0a046c2b30012018404681ff02860b1219cc0b1015617248fe42c5812a0dac4b34143889e048415981091a0a050c68c833d04b6095412e822d048e322467f8d1f23a234020ffc2b311b607fc335820189c61acc1d6834f06760d9c365876d0d3a287a0ffc83b0162262a0e6c96713161b7c4c040c5915e2762046c00900c23e9c062808c825b0cec91440c59cde1f443bb87c51ece2fbc8358e6f0fa21ddc3e38f1d12860d1c0b6878525e6040c5438bf112ad02364d0834720d61a948bc881d104a3d644b08f1d0eee0a04335816d25e6040c97c895080cf4ebc4e9400980ce0234030800916d20d2c7ec89a3018a296415686d0818b2da40628a5d1429031648b891903fe45e456b408d80ce0184004808d018a0d2c387812d1eca4ccc315881d10460ab478e90031e9a3c8c2b7412d896e04d40c78a771ec9033619092f68193128c26040c59236247c21f8201039a285c2768349247e28944a3836701920334062812d016202b43b6876f0dde48f47a685990f1d07360e682018d460ab41538a5b153e247449080a115b206d40ff8a171cf61124393408d80ce0184351843f121e13ac1a5870f011a0ab436c836725ae4aec3b6876f016219543b18f670ed63d3419c907b06de167498a867d0a2502360308067121e0d2c387869b06964e3c7b2896312a6023449f406780ce0024030843f04020acc16282b3068e4cc41b38a190ede402c370420180c210fc1598201058b13ac1a586a50db24b5c1b3870f0bce17ac05880ab0eda1d8c3b586f70669080646d89a680cf20c403341ff826a063c9688e831bd601d41b4408d8eaa2072033c00900c2019c10081ff05660d741a383670eda1dbc3b18f1d1e9a2e0c46f808d25764e640b686530582040c99889df13762f64183832104aa37da0ffc2b306ba0d1c1b3876f1706023415b8e0680cf0acc03381cd8dc2040c0b68f1d0ede3ec2033c067067e24440e687b90cb2259c0a18a2e839b2444227812105661a8c59d8d03056e1ee432c8a6280cf134415988db109a212c4a186a310760d1c82f8321167602b405592bb0eda1dbc3b886550cae1d8c78e8f4d0e820cd49cc816d0d720b142db91fd0e8e1cd43ea86ef0ef2073403381fe89a30acc46d86a3068e2cec1b384d112ad1c1644881848db7025c14e43ab8846128c038857706f2386438283aa88f719fc1a782b31372271c82f847b0eda1dcc5018f670e0e1b6c2f289fd084639f470c80c300e23a344fa46b7a0920c0a315c837232d158615b927e875b0d3c196c70f02f9050e196806d02863fca100c06105664cc446d8932801320a4030800904022da47ea8b628403018437e8b6703530acc04ac34f0da1002621f81a90d46080427384a11cde1f143e387d114421d8c7b38f1d1e9a1ddc7b286b70d72247c48d86530caa195c1a391b7150a4e640b792c50d2605ac2cc85c70a260b141888095061e02ac2ba87eb0ac20e4c00442018d462d941a587671eca3d643878ad1103a0c8454b8f1d20063d341d68a52835318ac0d4883113e506a641889c9068e0acc09a870f25760d9c54d86530eda1dbc3b886930ec63c747a687410aea05b45ec8103035206d48798a5700c60c8410049f395aa0acc1b549c990d6284a488c10f150d20a6030882905ea2722414c061122220a4418cf65069e20c2488c911032e23dc37e89a09393269c5b38b6917d639aa4e3c321137126de1908f58931f45e4569498794ba20b450844499e3a400c224497b9f4e269a17ac2f5105b424c73748298d3e20a41a7882c92232d947cf89a4921f3e9c4d2469b8cb24cb434d490d8cfe13ac825812f1d6123a64ee88af821e225e18d938a90cf219c4b3896512c221ee1a791d890cf0c8c1b2914b069e2b521b2c109094a0d92421c69f1f4e2682416c4a1230e3dcc19189a490532d949be899c904f15dc1d5480786ce) (ReplayFast.packedGroup 6 0x5f41b1836106320a840e5417d832a440a062c347018a05f4304876713b105f6474817d115e26aa0bec44f102242bc3298195090e040c5c78f3d10e634ea062c87b0189050603080090202042c0ff825b016e0504892835d02fa0da49f9831086d30d4479c88191b76194c0fc81e10d2631cc9008de282fb01840048101021607fc12d80b702820da40be93f3149505f605b84bf267216341d490af0d0619bc35293f311da23bc37381610a6205f42f282bd0b9a19021b4c1ff00c20024080810b04b602dc7e28140816f12fc99c866b272e421c87f80b682830d741a38393224a0da44dc89fd13ea42bc8ba84a306f205021b4c29b13621ff47b2429b875242bc33d86531e75096e0ff810100120d1c12d83cf06d2261c9cb814b1cf61c9c7598f1d0eda4b3c3d3908f1491072e0e5829a879f096c08081ff00120da487f898686d33f140ff425b820201841a3835d03fe002412d8987210e162c87f836907270c8471b4369936a26bc4d884190c19096e08081ff0d660da40808195021607fc25f80090b1a3d9412d8a7686d30bd42c343119cf604bc33f843f163a128c48684c1071e2cdc218860119f6429a0ffc10b02020184188864f03fe0d743e589de862301840048101021612fc188866b272e421c87f8b970b160d1c1b480b7a15a138c21886390c7e3f5c05280b717650da687f939702960e4c7da836914990e4e87f93970296284c4fb89bb06420a8c4ff841927b90c460858061001204041e78311068e0e4c3928b4a87270e4c224ce7b1d661db439284279d6e29321c9c3a9215e194c33787250d06163447988f1237e3f2454485cd26810c4689289ff13ee02c48ba83930e3e26ec3838310879f018408083cf068e3dec1a38b671cf61c9c7a690031e3a3c4c5b58bd906420d040da80f8879f01840808a19142601843518e6f0f8e3d3435c8f1d02de1f143b184a1068e3dcc88a8bd9064208fc42881b5139907fe91881fe875b3f248ef439393fe44944fb83790946107425f933910fe21f42c690af0f52194c7c3879f140a10c41e7436b8d0e1a0c4df43699cf63c443d341a9a71e2842080c0610012042c080839320fe0da40d4882d03520d3c1b1876714560ab43fb80b1157d06a61b584a10352043c462905302da194c78e86930f8e162c3ec8b1e83530dac1a381a886d72b5452b82ad06d50e4e1c990ff272e052c92980af06510e4e87f9397029602bc843858b24a641fc1c9842706420eb45224427a1fe4e5c0a580af24a60d1c3fb43ad884e48ea1c9ca57068e0c843fb43698b1a204485782bb268a125c34186671a760ce65ce8375227a0292080c10b001204040c792b702d704d40c7819b099e06143f184bf0dc243b402a91f9215e0bfc6b7410180120184080833f02d60ce441684a115b6043c3f28b4a8673128423187c51ece3d9425084630f8e3c7429a86a32586298c15c8347046105ae19f816b16ce1d9c569416b82d61a7c1a5870f0d36298415c8231103a3d92118d003254a119a0b5cad5021e1964829816d08de11b43ad871882c73c7419c41018202042c004882d02c641ac40e8f1d22ea2d0a0b1c23114be0d2c387816d02de05ac055810506961a7c275843f0cfe41ac7a88fc1103a207c32a865708a20c848018f4d0f26222c4478335262a16840b14231869612fc2c683390e321c8c7b3881704610ce61a5906b1ea220743298143a0063d340a14311855a0d92080c0610672040431a8b4a8203018408084a108c61f443bb87c71e9a3c743e287630f92139c21f81cd1126225435192c302da05bc7c08fe9068e4e6435c83350b3205ac08280ab0caa195c1888163a3fa04c43a34101821604d425f80090b1a11ac15d934502c6036405281010e79058e1b4810a8203128423187c50ec604d40b1811302020b041a3939886d30d1c25084630f8e3c740b684a1222a3dcc23187c71e9a3c743e28763026a113c08190f3260205bc7c08bed2732037c2298ec5040a0c3c66c433980c22d9c03083470012183c19c8a5706420ab43e787f7016202ac403433980c2042c00482bb0b1a1c3c54d81b5043e01fc59684a3168a02c48ba92d30ada1c6408186530ec627e41844329869e4b5a118d07b1d723c2a0e6c321205106a63048a2e82170024030810b03523e9c8568431213e0ca405881cd04621d9c275843f12ba1a948a1816e839b0ca48568431014a12dc271909f0d6619ac9cb90ff02fa073442a8775069e1e9c4158f96865342b421880a5096e138c4c588390ece256c3358f968463113c4c092751326244425194028353002408580611f4e06a489284b704620ca419c894101620d3c19082ad0fed0ce67a8865301621a5433d834b02de3c0c83d423184620ce21b2c41d00e238620d4c1a90e3a3cfc892898b130207348658d4a8673449419c836512fe1b7c4b24365a1963d4219cc989106e256a194c98912720bd634f89b6846312dc2c690af0ca619bc34c933908aa0bac7a8884912fe02c42518379083a1e7c118899085d73d444c44231886217d20e6c943131602c4227898124ea021c251841d00e23cac4c9843118f1042e0048061021607344168fa705d63e9c4c281cd06961d9c4b09397215e2544140823112790bae329866b05d625820e6cfa71342128417a898b068e080499081cc84034e5c85789571286))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb2434442318c4a1bec3f984c51f8506a649681a9142507360e69383125e299449441cda70624c20b1cf93133d05267c9899c82833c5c26840c5802a24b450880c5141d031e0328764815b281c9cf8aca814321b440593831255019620f85de802b00240508065002a42b483090d3009219a49df4015a0fe419405681870162138c7fc80c7002a0d2c352816f0e321c743b18fcb12be3dd4191812b1fee2ad200ac1870162138c7fc939721fe0052063c99b164e0c8c09589c302dd02b6832907f015a0d3c352906b26fa20944178996815b2d7c0e6899a802b02f400a406581420024032818f1eba063c09a8eab030e133c058818501a2325c73186e080cb028403280ad0292031c0b18231131245d40a08719211a2592118c0c70292058c2708ff902820cfc18b812b156e2b0c03784ab279105062708ff90281058e2708ff9134e2d2c597812b00de12ac0ff833f27910526063814906961a947ec89a30cfe0acc80786d68293269c5b482b306460d1c1b0876f1e3a45d45a540ad8142019400484b7018e052411884e1214e100c7fc80ad0532058c329856d01620baa14cc98b13261a8c05892bd22ea13a41e48671269e1c643b5833f12ce0b0c5f240ada71e02b40ffc4e1214e19c450d8fe31a210526063814908aa0b1c4d24149a5ce07fa0a0c67102c5031e1ad888d0ce24fe44a24065801202840a08999120e241425b82991f32061c1188b61148e02c48ba8b510e321c7c1e4840b0f422f34883879b07ca0f9c2f685ef08d211c422184450a764a84063806502910a665ae81cd85660c8c1a3836117aa1dba0a0c009014205040e642318862036489590a482833e640c380b1028208c44cd41cd801207340c380b104634b549af41cd858e265a0b1c4e1096e1bd40a1c4d30d2505069c7834f05ea0a6c49d410b8e0e119a056c4e1214e10c47fc810b0206041c9138ab9158a2b241bb80ac82171384853843108063fe4191810b163e2ae459080b1151e4af40b485c30ca61c7438f8f1d0eae1e6c3b782ed278207341be410b864601bc85040ad816201bc2558f2a8143002405080ad02160f3c5e7810b82821acc47c8bbd20c2040c8bc810b116a0acc9f68ad0828305041a586a51fce3d648358321104a29443bb90ff06ce0acc5ab4141869e0504830828102060d8a0a0cfd9132902b60508fd5001202840a080ad067e0d3c4c7869f1eca4ccc98f881d05420a9c1188a60815b02b409a84d0815b02b47ec814282832f3c5ac906b05ea4c7c40e8a5102c62b2a085c34f201a0d9a056c3190725028600480a1015a096c08581411fce109a0a0c0ad04b6042c955906102060d1c80693248217042c12d81408217096c1cb40ada0ca1222050c46d0142042c14c8135001215bc30780ad084f1e144e58ac4815b04fc169811913962d2c35183470e1e2a242b98a4d084e0ab43b6876f10764aec3b18f1d1e9a02b40b685390d7115ce0da930109ba2c7c3e387d88adf13441a3878513822b62268c671023229d48798d830d250a6623680a10216272c14c410b88da0284268834716ce042c387867102322a6c5a280b122ea20ec38c82ad0ec6295c8bd939889a311b4050839793424d7c3b78f1d22ea2d12050c0a10d0a134409a85131f32244c1ad83470f0a27045638415072d13460cb86851f320d6c4918347138210e46b88421082a2cd2050cf990012134434281350a26244c1ad80a116c62d541a38417072d144e2588671023246c453a44ed9b061a5a1cbc33f087238fa050c13f0d460b1c1cb80a115a10b1e1a386a3058d13460cb868506b6248c2688b6316aa0d1c20b84391ae11346342892306b6065c26886bd08722d4c1a3840b1ae11346342892306b6065c1a384391ae22d0420b80c5131911b6004846d0913061c4e58b5a88db00245e7846c88df3dc499d446d801211b41a38489132a11bc1918bd688db0acc2364489827e3e641a3800916b21a8c5ab82c781420acc95d883b06ce02b43b6876f0ec63c747a6939902da1ae416393650b721be2237c009030d11b67cc8b5688cf1dcc89d43838706119222acf6508a74b9c40e44518ce236c21e7d06102060e9e1a786a527750a067f390d306e24184081866909ca12c43528841069e4bdc8358281103a20947cb90030eee267419992f3058204b44a84143869e267c7e0814305010e4e4cf85731f810e0626792ee86d30d3c1b1c32325ed050e3388eff0cf641ec40e8f1d02850c661a78323271e4bdc081810720c22b4a100c44725be3b320a0c14120c2040c33480c902da262c78e83470f8e080427f841f13490c4620c8e6885332d149c1898a84b712c4334905a83ff1dbc9af41cb87f602920bec38108c905069c1878512cd042e5b3938115a904060d181a50531032644387cc818b0024191878c80cf128c20283a680c31adc18240098012040408581ff02820184033923100ce03148568431213e19fc73d812f0e4e3c740b780b11566032455d40c5818a019a0b0c3c70862253a062ce7b0e4e1cbc78e882502de3d940588ac280cf1d9c227885d10b2274c05880c5213e42b427189d100ce100c21884a313aa1e7c32990fc818b27747a882f50ca642bc4d54061828207fc08581010012018406283511ef60314352835106ba39ec0978f0902c2204c3948eb302061794110875f0eda) (ReplayFast.packedGroup 6 0x4d4004917915523cdc21f881d0f263aac2678185154a036495643298672063c09a84e1065249641a2933517122c5a19cc00922f222aa198c00922f22aba194c4531e6d027e0048ab11626235c1618329160e196438a8345013d0ca60048ab10d46236446b818f026a138492c8b17068a0ca2191c00906450cb605889e286533dd43b19348864727bc8bc89ce864300244ac917912ed0c6e2de896a863302c4519429f81960a7a17ac4dd10390bb634f85be85d710c428542cd9caa441466342c9a16a0e1c303409fa66a2e2404f42c7a1b2489a162d0c918b90ace25684e11e3e02e42a08aa0855b102c9b542a98abe17c2153c66f23650a8e299837a8537102c40740b786e602da018c3e3006100ae0158ccc850314dc66442358bf217cc2fe80a50a61071e34385f4835312547f241778ab6192a0b1cc4718a2038c1f7414b81364afa09ec09d257d042e06f8c4a81ef3f7c0bb40c988a641aa063c0d90c0210c426d40b78a3614ac19c40ad9f721baa050c37306ea140a04ac57f1ffd019634283170ce219840644015838e09b2004c009002a019404a80a1015a4ffc33486530282031c07b8f39016e0d449f98a4b15860ab483a40f7818e1b4c9ff86690ca63abc20184e11ff2050407b80b7069e3d444e389f5137201c4156870881ef0a9c4fe40c7818e02dc0a08559069a112205bc8110b1a4ffc33686611d5e10c405284e11ff205047ae84b7057647149a280b7244d032634280532529031e7578431080613847fc8141018e15644ff89f7140a26ec0588071055a0d9407b870302061e5c53e9226818f3abc21880a509c23fe40a08f5d096e4cbc2c68811215e0aec43e8bbb0d0619b481e80b7a43a0544320821f06d64fea056c0ad114602b4050886f10da0d3c05b89b31a760a6c50540b7869e02840c382f5055a3a1c5058ff9016e27c44eb810b06c902b605081870e4a283409e8558814312dc83e84cd20564f7c1c280ad014224ac9c78a0a815b12dc83e84cd20564f7c0c38725141902560328095002a002405680c710d60324481814b022e2da49f98b4682971384813868504b6014c0d786e3122e3e32064c86b1cf61cbc41284e1204e3d94064939f15b103264358f090206286c33082cd09c2409c34280530dc61c9426340c789c2409c06380c9022e0b1a064c4e1204e21dc43a868500a606bc7c686e2818f031c064811709c2409c50c89dd069e0c6c19682b308f60adc6fd40c9818e138481386bd054d031e0d7868509c2409c02986e304b63aac1a180c710f23e32063c4e1204e22341a292e70ede4b1a056c09500ca00549ef409580ca02b400a80090632282415980c7012a2832063c86d10de1352056c065002a002405680c7266203241598b5c81934cc47e282b316bd031e05681af0ca639ec3938f4d26620acc7c08b5c815b282450580ad10622832056c6d3141221bc59e81af05660d1432992ba81433e4c5e14065802a028403280ad050241840818669018e3f9c857825b01920c6c066938b10f90336869837127d9032612d90610206277c4d5834f0199031e0c9906d153902b60508065002a002405640c585ae356a056c0ad018a031c836939f0469031e0c389d70636031c506834f08dd031e436886f1ce2145c3508768818b02b45658a071cf61cac3d280c519ee2d6a062c8ff0d6623e473885170d4217945a6879d164502b69cb90ff0296061c8368fb5030e02d44d982a306522832032c0150142002403280ad018a0a0412d906102060e9c17640c584b64184081828113b2225c50940ad80ca03140568187018e28341a780c8818b01947db8345018a032406381868193061c50489d7083e22cc99240c580ca031425f86b311f223fc53f406582c606a403280c905033c6c83040c9a0c2040c7f383cf019224ca032c1a902c6061c14082a900ca29745af42a9941228344d9841f069e22cc82f428182c606a40c38aed069a26a4140806516be449c201840711ca2c92032c065030d0a064cd8979132d06a63428eff245e064c7db834502c6061c0d48281135220144cb905f12750a0650489b31256107c82f8f6f1f7d06a60c3922f0cd64f0c82d8b25093e13ec3e28eb31cf623dc495416382c606a41548fe7058a3e4c14042c59f262682154cfe720c2040c5098369125906a60b18bbf140d058e780922f16ae281c4ca8e7b06463acc3b6922f03263edc1a2836105522a4419d8d5c81430054050850c82931a144c1875d062e3df2062c14913ae24ac1628a06814300540ca8009018a02840e68bd1179e2d6c48088ff101504f64718a0c8143028409e81631e664f2c89384211311058e3698162827b028436981a905d64e3c36981a9139624a2050c0a102920c8409e8f931396262a09ec6710962111c610868527d20c5c81a82c90032008c09e8c830bfa13e42668f1b1f650c867808725168905265e78f931329028605081491e02272c4ff41498ce212c40d4887110e61a1418b903505910286506886f0142281a062c015032a002406281cd02920c663928186839b12fc338811914ea055c24384ec82932f3c50340c5818a16ec4358148818b00540e680c4862f12c433685850d210bb63c289de828319c40a042eb866224c20b1c1631e260c8c7e289a085933ee484a42c793b6285c98f8a14854f27fc98f89d28533)) (q (ReplayFast.packedGroup 6 0x1440008533017609347228def0a06166c1d0847082ab00cc6ee80371c8e01447028e49000205ec02dc23f227e32ea000ce0503ca392430f80091b7e08f449a826f00020ad41d0875324961bc40d98ce480a3381463881e500a20e1c7244037806637740e78e051c92016c2218c71006e136c31086151c8a00ac7254037888631c47248e0502aa016c49a8dbf04de00dc72283b9052100de0aa850307420ed401b8e428887073c7028e4901de3914004815500b6077472580e322fe3392213c0e319c9077630a8488839f3814724860f039e391c32486410aba14cc0f290690af233943ed87391d82109c0ee828f017637bc4508cba839f381472480090b16055402d8935092231c40e786331c8a142c13580e70885142e7228e050a07492c0738ce48923016c0aa860f0912392c31980ef1c89016e0f08e3080af015c02d41dd9c0a079472480091b7e08f449a8267051e33943a281b2839f39247028155126a183c00486451c960ee49b98ce5080e492c01e826e82ab08b411f823d197648646df4035807a499a019c035006632ec0048318806b00cc6ee81dd2746392465d81cf18e238c428181e9045a09147238def0a962384154808f092239141f08d6f183230540cb815102aa05048fe8d190d1a46ec3a38e4d1c861df401a41dd9bba073c63893a31bba142c0ee8e468a170ae490945038f86484c2aa869288e71a1423984f889db15444ac403389da00ca26dc0091475095e0048b088067136c7248def1bba02a415082bf045a095c6df93a3001228ec51c842b234e167c28880330e622a0226dc4db09db092405e44db89b613a612b80bc89b70ae47248def1b7e002411b80f089a3152c3bf446f8a560dd4065846e898f10a458c44c58aba14dc2bc918b238d127e2a5849e81cb039466e415582aa053c24e449f8c1602940d2828d21d51256330857081b7036c24a446d89ea426a06dc0ef01d232da02fc46d18da039c624405d81b6017402f43cf831e0f3a003c007170d125662080ed18f1017602e80da89131d1497241fd8912316c0fe8db8891307c40f78c6e890f0e8421b446f86e6140a1c4c3a1071111b607780e319c510d613f8312817f4804638409b813638c417080bf1a310c4e1898e40880f0154042402b877200aa1eec59b22b21cfa02cc059041a0f721f5d1e708850a5e18982971c81079e12f80bc83bb07a471841cf83ce38c2015c63308d9001605e82571b7e09246f7822d09ee31c40158e4508ce26f43988ec103ba02f411682571b7e26f43988ec10e7209246f786371c96001422440018a6e15746c487db0fba1ce439981cf000239921afc0e318e10aa631f93f08527075c01c92711bde0a4c72381fb1c610a4e2cd83b907ba10f421a924b00b2183c31983eb19ca37747258cb50f7e0aa205dce05007239248e18e430a7649c46f7817b080e0e841dc80bb1c8e339430f8cb51d6a1d1c7608ddd0fbe1d3c8f582b51c960a4c1af44079c9210f421a83eb08de3394958860f04260f743198059080d0f7601c920c806f0f7401b447d8842353205dce491c8e14cc702861f0086025c05d824d1bde166c2388ddd052a392c32091eb0ab610e43ed83eb0f7511c62ae857b0f7a1cfa233cdbf08e231c20eed1ed19c900ae6df8c710056390c23880450a7a31c44de87370fd610842158ea908ce171a015cdbf0a7a31c41d183dd005600dc3c081dd0fd237749b3847b84fa392a23cc28f1c9511c60f98e3088df00f402a919f04260212236c56304262262233c59b1bdd11566c18e4288a70f841f18e450766390a224c27b1bb911160a88e311a320b847124443851e3392213c7c118e1101e7258ddd0b2e327a1f7c0e701c63914638807f08790fb611682be879f04d438243a792d201c449b4397871a2c2a1c9d3a714650d5e4f185bd13d90d261ab834915e90e362878aee870f187c29993d6870b48244f1437b879217ac204837a86fb04ac98881451fb628fc0318e9715d10446835835502210bd6835835505e90dee27587930f46207423c83ec865b00241964369845a0cf21b3c89b15ed0d86833871925850c9e116832686972a941bc8aa286530024586409f813e0ca41a580091f8a0d84081810702122abc1b2d06115510d2e194809f0012242c558432986960ca21b0d0671d750d2e04f8361069504f6223813c86c7226c51a436186c200248bc93f315490d86004897700122ac408b8b7d160d0d2e04f834b00122abc7e28ab086a32004573434f85620d921a6cfc515e50d2e190800916260c8c004912515ea2ba444d8aff138a10c47578b06864300247e293f315e50c7e0048323162506060c085eb14e2320423e87a51042430204fc321013e0c7c0048ab106963cbc554434b801241840818aa520d6436c40e431f863e027a1a3c06f00da28c21a1c06d147d0c7e083831f0586344c78c8e1e86730b141598c448643027c194832100122abc55286bd155a0ce4554810910024494551433980122a94058813f09c23fe455182c5056623ea190d17900122c4c190838d160d0c860048b130012041c095832106472c4435e8af4864313840048af51ff24f8c57487131fb5027e04f8329064241fc1914331801203c204fc09f0653002455591791619027e1908323031e027c198832906720d1412884cf1d550ce634f84eb031e) (ReplayFast.packedGroup 6 0x128c058841d046e163485786530cde1a643cf896d0862071a11bc96912d610744b784a306f2021c49b80711e5625b42188c43220a31d20ccc1ff001212dc0cc8187160a231c570869f0162107410e8a370b1a42bc329866f0cc61a6411b843115ee0f2415d8b9d0c8216d472b42378b1a002446388c905764bea10ec4ab26224f8c38941998332194c7c14199a15e00241a38199043302c40e7421580120d420ccc10900120664850421189464f82105c4fd143a1a4a085c10b188901561e786e1017e015417f90af23f108269ce86e1017e0bfc1dc86928407113c004810909d905c61bc810902e23342033caf5273a0f3c05f84330862030c0318ae900ce2bfa0fec00915f907e60048b0e83ef00244f641f38d0a07be25b869883cf13dc04f41e1a0d62bd20eec6a50669073e09581cb894a042473b81688367040c0848c8b160d06661928a3283131294084814482ef13848134155801222fa09dc00913cd04e600489e081df108c2148adc81d712940848f8302da194c38c871d1f963cfc668837721220df2073c4a502123e8a072cfc513d5038663e82ec81bb0c6c4ba40dba30a04ea039c40f00e503062de9314817f063c25c90ec8003030406d82bf01ba392c0608001017e09d46f78c7104be096465d8dbf0bd2112206ec0c1050602fe63880bf0181036e06080010012079c65d80af200903066388e0501c603bc6728e451ade065406c8438817f339400081e701ba32ea05dc0c11749026e24d90f28127496c7c3406989621984348405f8012232a02dc13926b901661b98375039501465db8bdf04762e1a01bc6631cd9001e0038bde806707840f28e2c8063036c6328cab01d637fa002c54d26e900060008005006200cc1268cbb04e23814143889e8067002472482711c0a016c0784031800a000414480311c92381400280011c9618540198009050e0a14720835306aa00dc4f540339c9200c47028e4b0c2a00cc0eb8dbf047a00240008641041a31c476989bc806736fc72480311c0a08f400280010512392c30a8033126a09bc054805114a6381411e853d0512392c2cb86150012304c60b82b50b8a1d4c3a887350f6e1a8c0b7856d0ef24da438c926b0b3d0146702828900a100ce0198dbe80a31904322828700b2017a019c0511c0900c60028271000100167248001006600140188e050c42187c30a8e451c8e392c015829500bf109c6384031800a00cc6f78e49000211ec307859b0c22184c7238e450ad209ec65085db19ca32ec1d083b1012608e472182231daa00c2002cdef001239246df8237000a099c078400580020014724820b1c8e00cc308847a800b37bc7248dbf046e00cc004800101e209b402f8a3908f618443098e471c8a0164002405f801237bc7248dbf046e03c4136800108f6392401980010c22184c7238e4500b2119a028c1ef03e202ea019c001006601441018207040a05ec638809b19ca0a547248e470a6638140eb80091c96156c03482b480a300cc7248def001200046df823701e209b41338209057a001458440339bde0024724800100660144702817b01e209ac02f829519ca32d4760874f056a038c0738c710526391202fc03300a200240bd80f104d638c40048e050002017c51d81fb03f202ee05f8e4680bf010c70280010c82191402c8c7101c6468c6724051800209f4000827b19ca392c0198def1c92014465d823923da1d2c3f580b101ba03841518c711c8a0aa472340519942485c3494033801237bc7248dbf046e03c413380091c9208dc078800104f60ae46728a3b1c6247b40f987471ade31c439a8445032d00be0fe8d9f18ca07dc700402980be014463240019bba00cc70280011976037c6728e311ade00bc18940018052391c72480331c0a187c6ee800103ae03940aa80bb0c92391412b913f1c92381430f85330aba37bc0bd859b07ba10642384155805200cc10c800081cb00a47238e490066381430f85331bba00040eb93d918e100ce72480291c8e37742ae80090002075c0198cbb01ca083c6df8241251603c4398826d0e72055430883eb1c95055612084c481cb00cc65d8e49000231c4072800902aa37bc12280af01e105560048239200903960198cbb0052391c0048e490002075c6df8241251603c439b826d0fd60374672828f1c9602c415140338052002472480010066083c01c8ea91b7e37bc11b9004806713a410e40299c9200a470280330c42391430a8e4b000216442c680e5042631c404d913719c9026e0718e04806700a47028001001239240198cbb047e03c4137821301d231c2019ce051bba39240eb8033013633941098e3118e244fc702800902f6122414b8e4a81cb38140048e49000236fc11e80f104ce0a3c6728d6f07de065a04dce491bba38140198ce50012075c6df823d01e2099c2ca823d0012077423c403383ae00cc6df821306bd00ce004823d0a7a0ad43a987352392066422a8c70805300247248001042236fc0148cbb04824012014c0011bba00a421a8e30805308446df821518e200a4724853d03ae33940198def04ee0924725809b23ed00ce11b803280a303946ff403783122c42019c5110e6226f2000c0331c92377470280371c8e07940288001007a055449a81b3197609ac06f8ce5051e101c72583a108a605da0d9ce051c8e079449a8e490c3e))) (q (q (ReplayFast.packedGroup 6 0x7647dc868f05de19420fec1e712e625d434281fd124625b20fec84f12d5079e0b984a903ce28f43e687c91f964c420f3cf9903ce06ce25487cd0f8e3c747cd81b283cf1a1449180a506b612c433880550f9a08ac3e386eb1e3a158c0b6810308ca15242c980ef0396073e0d381a10611072e0cb80da835b25bc25081ad12d506fe3e687c71e3a3e6c0be8a3706222b820d9c17d035a2c0a0becf9b030d05ce0b9805502fa06664f4805516160d0487283530fc105f602a817312e205f432986711f062c020bec17300aa05f458086851dda2b8c4b8810900aa2004577417d80aa05cc58590af0d0a3bb457184b1054e1a5c2ba88cd1196160c7dc805516121a141ad89230dd62be42f2840f07220e341184173868205cc4ba868509521f343e287c70f923acc78e8a7921ca3e6c0b689ed160a040c7cc89230ce212c458781fd1dda1a5c2328b1515ce15d48514173856e06d43518173033225bc250817d08c5066635187cd02fb1f143e387631e3a3d340b6816f1f021ae408180a90ca60fca0b9c685056e06d43388eed02e505e673784dd0f8d05ce35181730f8a1f1c3b18f1d1e9a05bc0b6856b0d7105ce3e68463094e25a20b4c36f0882163a08bc0091615040608081bf04960a7a077c4af070503ae257817c81a74c9c3e6405589de03ac271805501a6014c0778179224613e400481170c161354461889b10c1045e00488c102aa1352077cf3520ca0642075c33f01a703ac19d80550d4e138c06940eb836612e408b800900aa13bc0e781750d0a07cc78081af05f6198c07580ef02e605a446488c722ea180c38c877b09f21cec75984d924c241720b9c1af0ca605cc00480b1084645d438e871f0e463cfc3cd88171a962b9c2de86b482e700240e58ae481df0bec2ba8685033229cc2c08273014a002444d842322ea07f44618a350e3e16f439d82b10fea189a075c1af0cc60bec34284b900122bc4460815515e6061c21f80eb15ba03bc0b9860309f21cec26c839b0b061004519839324be030c038929c82e72b7421b8aeb0a0a13340b940eb918203aa0e7c1b3022e002402a81f3035e0bec32982ff0dc227ac4f1832d06ae108c0e78f010272227409d41cf90c22194075c58101d506ce0048055036605d40c88f5d039e061c4b787d3025245d41a28f04839f05d40c88009039e3aac3e984cd068a13e4995889b0c1625b20e7c00912d64cac1a287d28367073c0f38209036616f400480551e0204ec21187990792245457b4209801201547808b0483cf06cc0e786bd039e002402a897503e6042410a812b0b22071c4a541cf801201544b58f011df2061a0d9c117001201544b98f011df22c0a0ccc009113609cc57d4179a0fe0cfa08bc1170ab2015208bc17900aa3ab400480f1067607cc78081170aea162c0aa88d31176230c463839106f2101425186a311d61e1c1d2417986d208b402a8be7068105a609d800906cd050e1168340822f015475680a5096e288a075cf870c0a1cea069c1f31ce219ac77d86c680cf10fc08481690b1e1c6202ac00900ce034c4f78af500aa3cd427181910162226c8ba811715fe1c7c58382eb254e1e6c5888ae914d6106c55885c10985034e27b809f0012019c57a8055016241fc4bb866b03fe06cc5838801025612943f68ae901d63e8a033c06700aa3cd40c881170332015403380d3028605e20e5cd4b1d3645d20a1c0090286072c08793f3139d072e058800902d2200438c906713c1066602a806701a605e4004833b03fe421c1ae8355017a03c450e80af197a4fcc1c241799e6a064400489e3022e061c0bc88e7154905e6004833b06c203c2069c4f701a6027a0b0c89b139d034e0338055213e002419d908706ba0d5405e80f10b2202bc15282bf1959019e02a84f700ce027c004833b03fe03c483f80af01a642b40048161086e05e44b78b0315c20aac037894c82f313ac21f8179021212940b487190d4a0d5433f812b1ece1ed43b586dd071e0f1c06c91bc82f300244b989690b824b0c195841a82c341fc069800921fe08dc1a3821915c2087451b40d3801225ac0c38add00de073a033c05503ce138c953909f20fe42b420180090cd60cec0ff80f1015e019c0698b0315ee17041e4879881a710fc00480d3021212940b487190e3a3f2c79f8cd106ee2e640959311039621a451a40d389d600244b683c90d4a4504961406780122bc457585eb0d4a0d54961867f28021c6202ac33f0012015457a8067001227bc8ba8719025e3acc901817880cf002402a81ff160e235c46c84b700ce05849ce83cf031e02fc370820901a64d6a0b0c00900aa25dc0d98af5016220040b48f8315d21c74329812b1e7e072c66880eb80c6439c1a140678012015457a81ff160e019c4bb810910024494574405589ee027c075805502c20664058915d001227b435e89ea82c344940bb8143169e10fc275800915ba2bcc4f184a30d3e19fc825812f06b2243439384c1071e1e4c0b08aea80ab4e741e7820900aa11fa0ccc009069a278a0a1c8a3027503ae0cc800901d625d44b5850712e503ae004823d047203ac11d84b709c2050c778423d8012194c3388f83047508e600480eb047208ee0c38b050d7a2c0a11cceaf1a220ec434941c7864a28f2075c00901d5066600484b703fe44940cc8969106620d44b7896b06f2) (ReplayFast.packedGroup 6 0x33e343905c816b015472040b383ca41a2035c0551c09017e06c80a50e79013e34f801927323c2c98a83350582194c2da8221178100660ee80190676015400480f1009e4b0c38c8eb300d62c34842805e80d7002400c833b167e03c202fd0e513d1013e00c804f245e015400c81dd04ae00240278fe7160210fc19d80f1161a13ac3528aef016a4b3c2e087190e3e441c3b587070f361fd457c83c708362b8c25e83950556108c70c88fd07d2018c0618377078210042ba8626809f0064027906d009e00640ee805500120cec0788b0d09d61a9402f8197015e2bbc05e92cf170a1c643b59107078e10bc57c405f8012077402a8ae3009e01540ee8019001225c419d80f100be073c577817127da2c02027c05503ba00244b8806b13d2013c1a9932b01cd01ae00c9065009f015400c81dd04ae00244b8833b01e20b4c5868aef259e1c6438f8eb30e0e1d343cd90d70b8202d41558423016603cc70c824307d20f241e5804f019e01ac03685430dfe06c20eec00903ba006419d80f1042a3f9c111908f245e2c1c10c8af48447278c10c813a843b3f9c5814219824a4b3a10ac01903ba0cec078817d124e423c4bb8fb7068a2a2c08190611ef625ba0bec7cd1d2a05f2106c58b210d07760ee80191fce0cec0788bcf111239ba0bed2cf02da418c0be41dd83ba006419d80f1041a08543e687c71e3a4b3c00c908515e9085610681dd003242144bb420da0de08264e5896a83fb11d404741dd803241940fe906f03ba023a0fec9770f9a1f1c78e8f9b02da418c58341dd80320cec0788117a0d620744118f1d1442045c250896f20c224244b54117a34a25aa00cc0550032045c00480190183272c57940739ed241aa00cc00900e6006402a80c1161901ce0398341045a183c1aa869f20d6207478e90031e9a45d40b781dd1e161ae40559156839f002446640eb801227ba060c009018200644e58af4818300240759089018201540ca81cd105a04ea075c0c1026a050c0788073097e07f42c5882d179e04642898a750ce205740e780eb0d060dc41d9836b05722e7432141fd83ee29d476382f483ef20b45e740c18012030400c897709522a1457a40c180120304351835503b74ee40ed860d02de4c541f0896a83cf2dc45bd8da683b720343ff8814818312a4890407380aa01cc08b801900aa01cc0608328820300244f440c180e6015412b807322ee002402a8f4d01822bba039c01900e604040ccc009162504060398acd03f1023e004897280e7002400c832300e601348358973104605045108e6f160501ce19182d3005b41ac40e8f4d262a0d5480181dd0b36208c5108f1d0a0e044483786a309ce461c306816f02da39bc2348413011e00b49b287930e1a1e3a026d06f162100de3379116803300240398037265e015425f86851ed639b417f80190dca0044009880a80331a147b5932f097e04d447a815d101600640088084806f015401b8b0b009a01544f490e50e4e1a8c7a6838d0d71022e11187470faa1a040984037809a00dc0d088d30202218201bc073009a01540ca81cd006e2c3c0fb812f06a610ac045403780e601341a0803700aa065407c81cd0d0a12fc0ed86970ca6198c33782ff05e60bf40658b6f1a4a0664123825d04f209ec6788d2b1a7e35cc6698d5683b701540ca80f9245a0bfc17e81571a66359c90081db1a7906fe25091f083330d14375869d14f612841a9813a82f319bc8754037806e0154026819882030d4c080408b83ee38745824037809a1a1403984bf054e075c279805505a60d040da82b72442065498581cd1bd64b440bc803703ce1a5c17f8f79037e022a0f3d30b037e079a01bc685006e032a0f3c583056e12fc0eb808b1d0601d41068027044a0a7406a843b073e2eb424e408b845a04fc24c8137004e022c1128e8f087635ec6b08d41231a3b2419741bf917a234443284a7166105e64698861118e0d4c0bc41018f62439207ac4bf0d2e194c84e404d80aa01cc48981350d0a144c0df843f03ce01cc09a86850a2606fc1a0804d0c6a2bca026c6a30942139c21f822d11ea1a1425f81351cde42743e287c70fa2194c3b1876b02d23c747a6870b0d2e05bc0b686b90b3202a40488103021a16d41ed90f300c6480408082a1048e09541848d8d05820cdc8fe8749079a013420a80f48203073c1ad92411ff61a2418481bd0e7a04020f3cb0b16122be42068aee83b345d457941bf80aa2f3c58041ad86a6204a0c5cf41260505ce0df84fe80e705cc0d6807300aa27a44b88a39064a0edc073cf01160101ce7cc8055035a25c40b98a39064a04ac4658073032e01b407390a11602040c33880ef031501ce584897114720c94095868515c612ac491807315f106b634281ad03b225d449381e712e63c044b78f6d1ef5079e87287271e9a45cc4b541d9835a076489a81f683b301540d6819303b22ebc25484630f8e3d3478e87c509ce1a14351816f02da3e042c790950d72040c32983db099a3a040be41d9835a12a423187c71e9a1f1475986a30d72076487289ea83b344d41ab41bf883e25aa0d6c1bf035a3e644b941ad837e25d40ec868503ce06b20dfc1d90d0a05cc10481fd1ed6079c0df4209947a1eb408481e7160907f634281b303cf19c4258869683b31a140b981e7106a20cc49b81fd0b0a15f45118f292742)) (q (ReplayFast.packedGroup 6 0x54e64e8efd1b31028613b8275014104b661081b525f204b41398153029a4c1477b41738d4a1cb48254169804a004c06d81dd10ba297445c414982660b3a0a2c47d098e2ca420e8b408217337c08580e301d231fa098c5832635045e5e2869881eb0dcc1b883ba81e31a1c25d931881df173c73c8fc923c1038600a809e818712a409493170f9903061f083d7281502ae69382d71a51022628d846e80e74a1c01a815680c30b8c674404d8cde08ea016c071104d005600480610029005e08c8218802b00b40398017002a013409a89cb011202ac8b18148815700248bc8af481130024552402d80e6005402681351fce0464338802d047a0b044e5800915ea04445794073811201cc2ac80148113005c00a820d001203040268015002e162c30784e70d46272c08b8bcf02060414086843f094239bc84e80f50f8a1f1c3e486530cae195433d876302d23c747a6823d258605bc35c8599058202ac2e383370fce067409840658582044200bc009002e01864e588be802f13d40268135002a018404484b3002e260c3429163062e17e42fe823500ca03cc14c4017802e1f643e28f67001205ca00bc009002e2a8a044c061002a15640d94061809a002404488bb094e1f643e38e9f0342069c0618061118d0226044804d018704643388a751d8e08ea044c015009a04d40168009037e05f4231402da2c6202a00bd17915d100560268135001200b4342808920ca0054081811702da200c78e87c709fe458420a8afa802b022400b8685009a04d427b80090456272c0618bcf100610e45528af315e21a8c161847522c210ac07887c50f8e388c3b18f1d05964d3c19b816f0a3249cc77680ef044202a400a40c3802e272c00480e11549022600b868500124c2c27f87c71e3a419451380092616272c11584ff0f8e3d3402684bf026a00240ae80890ca63e04579408983622a9200bc04d026a1a1428981c7002e013409a90f300f6018c42993010432458c91786850a2612fc0048bcf094239bc3e8870b06b61fbc04480c301a2113423683af01ea07e451e842b20b1005e02681350d0a144c0e3804d026a1a14289922f09ea005c3298009261606fc27d87c71e9a3e0474f8bcf24c6342c5794017a1e612fc11d86970426005a016c009028a00b40399061020606340b640738012045c5e784a1021e01ca0d9c009037e01cc0708bce80e701cc558402d809a13dc004822b000235bc0a88e310c9e0bdc5568ab1005a2aba0a2c1b30289071e0818116831b1c6478e8f670f8e4cec0f0408989ea493c02f815f031a135c04441b3809a3f9c0048bcf1cde05f63e28f6702e7272c0f04147834e068411c4145809a0c7c0a081f6824b2f4c137411782da04945e74017897e43cc11d823d007a021400b82d108961a0c8b840db804a0dc48698122816f357c6ad40ad8c223832026c0ad0952051c02640ad80120822026c04d015a156405b40ad801201344ac80ad01b502de02680b681c3043c79040ad8f9a1f1c78e80ac81b7002455687cd0f8e3d345579173154902de004895920de2ac2056c16d0012040c0848364809b02b4026866b20ca02dc83091130f9902de83787cd0f923f2c3e38e9f0f8a3d9c254800915320424668812b0f5a05141bb8a3f00c63a5c0f08e7f15d10136056804d272e00244b981730f8a3d9c835906512ed02b605b80ad0f9a1f1c7a687c51ece00640048f9901c21a8c89886b901b60782070c0090509036e27b84e707b6163c0cb8baa815b02dc02684f70012038446988d520de2c4c1ad80ad160a19c40cb80db037a046c11d40ad8d0a002409588d511a61f343e48fcb0f8e3c742548109278a452c0a280a9038e018c15b81b50496085c10f8589015903863e687c71e9a1f143b184a9009a006427b80090d4644c47c0871b0d7202a432981b3020616d4258846506e203840d382c127320cdc1a2822104da06f40e540e189521c6c08187cd0f8e034e7a68f810ca608f205bc00912ea02dc7cc897706aa1a8c00481da816f00244ba86a312e625d406e896b145a1ae2026c0b71f32013205bc0b70012034c07840b7809a02dc0048019106625dc35280e112ea19ac3eb82430d9225bc2e584a11f9225ac1aa8f5f0cfe453420c896881c3002407886a525b625aa069c7cd0f8e3c743e28f6700124b3c0f0404d801203c4026800920ca07f4069827b161d034e3e687c71e3a0024069827c809b0024070804d011d0386070800901e205f408b40e1801203c400c84f70002091c070808f03662c3a070c00905260382123c671048e1a4c909827281c325d4070897685273e7c00480d3160905f6004817d01e1045e0049065022e25da142d06f162509f69678af284f712a43518a85213a1f3438d91310ca61f143e38103015e02ac11e87631e9a0b0435c9157066d074e160823c815b074c14480ac84f310241f841df83be1312139c019235909c600c924484bf0064816425d8032027a12cc0192509092e00c8560849300645cd40698d0601a2123c6830929091600c90188487006433a424180323fd211ec019060d08ee00c830a84730064182423780320c0a118c019067908ae00c833e816f14bc05b41c180320702111c0552685086600c925a842b006460c41dd85a62ce20d8c2d3055d05c615883aa80c3006403040f3889a1bb2073c4930eb1) (ReplayFast.packedGroup 6 0x2400c817d03f2423c55841f982fa002400c822b1f6e0d1412d8f7b155105f600a817c831b17fc10b417d803200244e740ad815a05f430f818c83670a340ed40e58366027c00481f9161e0aa400a80e483f300240d98aad055207e400a89eb20960d643938f1d151a415c58141f9813e06ce00482a903660a9c4f582f7043a095c00981f8843b3f741ac8f7b043a25ca17bc009054e27ac15482f71e86208a17bc2a900122c3c34f82a71ec227aa153c009055206cc00a825703f2004c0648b0e845b0a9c19840bd845a02f20a9c22d02a504960928330809f013c19842f5845a484207bc22d01ed096612c83308497092c198429385260cc2179c71106610bbe32d833085db08b43c142eb845a2dfa051c22d01450a9611682a485d308b494142e3a4a20cc2170c22d1149070e11681c2841b083419842df845a120a16ec22d24d90b6e116921285af08b46e242d5845a3a12167c5cf06610986130833084c7098c19841b7836e0cc20dec1bd0661095612a8330849b0934198425384a60cc2127c24f0661089e1138330844b0894198422984520cc20dac1b50661071611681c4857f173419842bd857a0cc215cc2b906610aee11685e084df09bc198426984d20cc215bc5d7066106e60dc83308557174c198426584ca0cc2118c22d046107e612b82ab03f2027c0d982b580aa0ad2155c2ab056e002412b82a9013e27ac0d982bb12e6063c3708deb079e045402f42bb95e202c408484a50d3e10fc275816f0fda1c64391876b102e0f6498a42b794ba0aa215ac66b00490a9e35486bf054d0126275867f02563ef47ed401389c212b402a90610cd2434c33282af01ea1b2402486ab1b5e004c22f42af80aa315c3398d108557002458142a980122c42153c5d700250a8e6878026853f09b434b429d80320b2a077c5af0361004e00980ee82f3004c0bc40938026024a14cc01308d90a5e009873a852b004c1d6415f8026057a149c01306d50a160098bb484fb004c5c6427b80262dd2136c0131f91039e00980e684d7004c3d5409580260252133c01305d1097e0098dd4848f004c875424380260f1211ac0131a75085e00993e48353004c0d4420f8026097a106c0132681082600990f483fb004c7c241f780263f3a0f0c013101507560098c3e839f004c7c341c980263c920e3c0131f7106c60098530804f004c013417385a6027a0b4c31d1761059e00489e282ab00241cb412d887a051468e406180c204b41708b90825b35941738d28815704b416d80aa825b33b467782d519d101860308cf2824f399c3c4411d824e047420584151681049e20b842308562cca08ecb5308422cd207ac0551f29008e00480f511a622ac0118f5510c1008e00a8022820f175419840f5801222ac011801510c204bc07a88c7021e041c46b8fb7068a4fda083c4a1002a466c43040f5836206840d386690f11036e6998d5b05ba362a011c009013e232c45580550046218406d84e306a63f443938f1d038e415c46340db90c222ac7aa88d2810318f40e540239156008c0088081031e047402a818f1066041c008801f02aa02e40588c8481870adc19840a58172072a040cf5d00aa06840118011034e048c04082de814313d426f409b834a0684940916d0661020e1338d9906610206296851d1e6a19e2036c009155901660048aaa804b004c364800509c612dc2b2402189c64a9a00dd3970661004e0108013001220d2009c01302060dc40048109020e232445888ac8027006c009802100b20204004888500da009202cc021014a004c00d805900c6020c25d859101ea100c2168e9d039d01660048127004b00940e7801501862192012c021014a0dc40098025107a4a7c08f88bd2456313a010c0090136016401088a9014a149c28d88d50142015437988c111a2176453440a1839e00547aa88648137016401088a906e200244568a751192026c0e784a1150a230204dc8d5014a0dc4293851b0de6230446885d90162108c2de8cc5198210b49d2405980423cd41b890d3039e026c00488651192016499480a48137008479a809a804300840c7809b802a073a010c0210329016689488d8804322a402a80a509e2004c293852b004a148c28d801b00b210c42168501004217642ee809b0142093c16891230d4e1afc8b480db03aa02142c981eb210e220206dc05506e604b40b440a186e2434c4548265014206d400488ad1182232436f88bc8143004c291851b263a164c843409b8a36029445480590862149c2ec85dd085a004c291801b056e02142c9908701b6022625f8ef52399008605288a900b210b42188055097e004c01280210a46006c04480a10396176c0b3809b25961a64349849b0602057204dc0130a360adc34991cd03920c0404d41678026006c1078084811322a402a808924ca1b24335920500122194456817311b1022602a81db00b214bc0b38089014a13c467e4167814a13c4012802107ea0a2c90d81670d61016602a80a50a4e146c02c8ba3215a180414782830bb2076e5c9826b0661072e1368df30661071e3538dd2830733940c18e4082fb0a840be818c837f002457741b38012233a0d8c009115506760048882815b02b47048e110c26384a056c0ad0c3a185c70a40ad815a382a0c6cc670c361884730417d8c32188c72e40bd817a3272030c06119dd)))) (q (q (q (ReplayFast.packedGroup 6 0x4c4050822b03e60754346821f008e39d405641d580321a4c2c88023026208ac2c481d514da2de485781f300aa398c11641f38456028434180191cce04c402c807f00f202b434982130f1102b63428493091a006401180550d1a19a436281c90d86048c07e85ab0c8210f405640a1814208aa0a2c1430155028653984bf0d2a0e2c00c90d316f2398c25f86950d821b0c0988019004607243628a730716434c4088055047e01e40a6843d26a2048c117814501fa03fc2d880a103e508fe539881100aa08b621e814516e5081e4d68a3f1fba28e20fbc01512e107ce02c8055032a2492036c12f00d907860f082311975078611f82311c91071e5798b0b10b607620bfc40b02fd02b605680e4836f00ac5d041b3801228e20d7c02b07d904c625f813083531b2411686ca814f02c4053419f99463a6c9e24197834206940414185840a47fa0bfc0b1055a0a6c0818795058d05a656e840b15bd03c609a818504fe3eaa065c433077d02de00681c4805700ac19382b8814b065404ec015147100ae11882b8805300a40d780a5096e11cc26686ad00a614143378095019609fc05b4029835e029401584cd09f203c401584cd09f23c340fb81af00aa027401481c3051a0bba014c02b03ee133427c8f0d00aa00a40d9414d91c21a62014c4b70d0a00a434c40a78b7a2372014c02b013a010c05c8097099a015427c819711c216443058437005102760fb802b099a13e4786805503c100ae0fb81af014a01540158083013a029c078c6630cde032a053c28d1119027601580a71d5612dc0d780a50d0a1ba427c835b013902de27c84d9014a065c34284b705f61a6412f82970ace36a204ec6af09e6014c0e7814d019d00ae25b86850d3206bc2aa80a703ee029402a84f30056160c14b81c7093e076c021809d017100ae01581af0aaa02940fb826700aa067c0e182f30a42127c14b402b835e15540528247014e12dc2828eab03ee065c02a8663060200ac0d8868b0ac6159c07884d9016e0a2c6d440b7835e02942aa866300aa12dc0fb8eab0a0a029c180802b0362091c2b1835b09e645ac2b481db0086064409b81330db6009a015c2470a3e1abc103829702fe00ac05b81db008606440d4815c814f07dc13381af014a065c02a844b0ef607cc2a380a7016e4cdc12a81b7036a05a4268426780aa099a0fbc1af014a065c25b81f717950536029819102660534138426789c6499212ac5af0b46020a0f0c28d010502960118be7032e12dc02a81a50342004400f8bcb0149065e0cb8ead096e40ac2ff8f990ab2133497081e120f9065e25b902b099a141431f90fa82d30db412a8168800f0064003416984ce0a7c02c8d91032e4404240848b078216440b4910105290a7e0cb848109160f04264858b0a1200020cbcc151b2201540cb4295888e2e7c143c0090aa1065e2478ea5032d099e470848d09021a6212ac019182909460048958840700ec0134005800a0aea08ec403023a3a2c0a24081810209920bdc17b1749058631f863904a904be004812f155600540ca80591add04be0048aa5016204bc21886011d5e29bc5548aa306961074166412f80122a945538203025e0584267800915462a94058805903362564037885715520acc1628c4084070024552840b00b23fe421984e11552226c4e7939d0242080c68a412f80122a9c552805915460a1c09789cf0336063c12883cf09c209fc5548267069635aa097c391025e30f2143c00915462a9c55280b112b201bc1088339155105ee0bd91670da909ee28f852504b909be8b287af0835081e357820684d3051c14f402d885200b205bc1a5016d09261248022845f08bc1344265a2da099200bc0170045051e0a380228433086401141a7834e19340d840938032024a133d2a90096441412a40f5896e015407a86c9206a1aa4133425d84ce07543664255993a09ba119c00915bd06de5ed8bdf046630320abc00902ad0126084804882af0d1c1d340fb8862180407d80c4829328c420e8a3281f710c4300827501f642b432286470b52151415d40fb84ea0364143828b0c0210c47568055034a089c37984b70c8a0aac14a8191240a193c7158e21061e3762077c2e9049d03161ff83fd090a44aa05bc56301dd01ce055801905ee01cc115934f004601640fb82a68157006417b80c5015603ec05b40ab8012016400c8055015604044b8933d068a223412e40ab8292031404780ab05ee09846c08d870c3e030c6a84149a2660162062c2bd04c20064011827b045502de05582f704c2006405b82550aaa03149ed814908ee260c07241498032008c11586690d8a2b3c07391cc818b052402c80c519e9052600c81210cd208aa05bc2f7016e0162055c2f701560524178822b00b2006476582fc8293006407dc2f902923de2055c0ab05ee006402c8157045619a407d415780b200640ab88e103c503ee07d80b7816e359a07dc1b711c2048c07d8e828157164400c80ab02420e2c869822a840f13cc2d584f881570bdc02c80ab040e0bfc062c0c51acd0bfe6768ceb19dd0bf6004855119e90bde02a81948553078c02c42a7a40a0d74649426184560984361801900b20a9c78c8b76854f1e2402c421d96021d9c58641f983f2085e210842304ad07e6577842b15e105f6004801515ea423c0b3405982fa015400c805882fb) (ReplayFast.packedGroup 6 0x28f42de8173145205dc51b93fd06f222741378d77191e194c0818c950475006e04689ac801f3f144d6400d801200a451f400589c612dc856866b003606a421b4003800600ac006800502c202f40a280ed00f100160018047001a00ac00280bd039207b409140058012162c86a80a9025e28c4519800f096e00140188a6b146d00c675784e11a2218e40a5821c801f06cc20c84a71b55000e006802b047e003c023800d0056183c02a80bd00e607240f8803101ce000c07886010c6201e400491d680ab003c011829303dd003e006800e808f16340eb800d005604bc011860f039202f4039800f01760a4c15f82ab102200c4073800301e217ec5ce80690242078c0d781a705ce04c2001c5371dc21f6c3ee8ec10e6646340019014806314dc12981450502077c39b81430f7a0a2477080f0801f01cc0e48537005602f430780830c820a241478143016604b2006c02b004600340748031001e19042fb8047037209b402a4047801a00ac074800f0c82011c10e8692808f093414780bd028a037c096400f825e16340d5800f26a500c6074800d004612dc01884e11ff211842c681b900d20832018c4b701d200340158559004600c4470803d0c8219242fd85f70866084c02e81b90522021c20381db079e0a3490280f48063012c25b84ef01d200ac01180cb006236440908b791716011c05c802703b604cc07d810b093a055c2b380f2806303a40068023006216340dc820d0d060ea2018c0e9001a00ac018810b045219040ed8097017a033c071812c822f01c4067410b81d200340118227049a09b42c281568063012c06584b701d20034015812f0046045c1138225049a055c2c2857d0362112c085803105162f74093415780561904147810a822f0874114869081d30034011829301d212dc09783a90d3249ec0d5800f801e077202ec8e1022d00c62778031021610c402e412782ae0a1c0cb40e9801a008c149805524f600f4131802b017a051407480ce80ab2044051400d8056015416e800d05d2049a02ac02b024e44fc02a41e183c2033c1d18078837f00540df42438012109211fc0bb0381047608e8bc900f108d69ea81448103021c067401980320202118c019061908be00c92e2835300640d4422d803209520b0c01902c1009600c80248137006404d41838032060a0a9c01902a5049600c8124806700640194031803200c2017c019005d08ae00c86d484530064179421d80320bba0eec01903b9084e00c828483b700640ed42058032090a0f9c01904c9079e00c8dda83c3006472141d580321b3a0e5c0190d91072600c8dbe838b00640e540838032020a0e1c01917c906be00c8d18832f00646264193803238020c2c0191c5905ee00c8dca82bb00646e8414d803237d20a2c0191975050e00c8ddc82630064726412d80323392093c01902f5048e00c8e3081ff005457140fd8012005457c40f7803235b2046c08d147d03d600c8e4081e3006472540e7803237ba06dc009002a2aaa05dc01901763162067c01918e102f600c8e04812f006404b80b900860a3c04140ab807a061410285150389029600c8e48814700641ef40a18032305203cc0191c8901ce00c8e4680c300646b740018032000202ac01900f100d615e821e803300d400c835b00a9016600a82568033006444680558032038401ac03500b2006402a819300c2048417e40618142015401a819300b20184051906119ea050c0558d8b05ca359a030c055006a064c02c807320c20514030407380aa00d40c98d3303ae12c42278059003201cc6bc90d302860984055837f1b0e036c1f18ee5192d028e02a80350326006454a804701fe356c05182df0155028e02c8d8b05b2359a050c055006a064c11584b1006a016400c866909ca434c8ca8ed101b5020628e85290bb2065a028c4f70052027a002c055000a42b49ea80510102008c07a866709c609ec13e82d50fae0282028d3d50046015400280f50cce138c32f825d0afa42b427781b70c7a1afc052805101450296002802301ea197c333805509c609742be81b705da0034077400580560012050c12f00aa00240578551190900160528055174a02842d4800481430284052c0a505c2070c34940a581ee12dc2c681170aaa42ba050c055017901e60f08e0480e7117422d919501b500d6050803500324d3a01ac035014208ac039866901cd00d601a80190046063201ac22b014200643608073006a11cc070403580f2015425f8035114e0284943807321da01545d38009014901ce050823100e500d6050807900b2006401a812704c208ac03981e3026a13d405086c10d8a19a400c8079006a12fc011815100764d4409180cf01fa016c0e484df0b624fbc078822e824f01e402c81af054a0b5a056c0ad2409039e02c80550012005410e40ad801200541aa8b0c814301e425f801900b239b43498f170d0602840d581268143016400c815d11c20b2c41f4079897e016405080790d263c5c0ae821316ed01e611580a1015a04b40ea80ab04c201e48848131097e006401186c503921b04333865f053a3fec013816507a608a42d982a901ce05320eac01902860bac36181c1a7aa079a096c0a121e604d411880aa815b028402a81d521ee0284056807f0382016402a812c83ab4eb49ed40ad8456006401182348143028411880c28143)) (q (ReplayFast.packedGroup 6 0x2bf2001c00300b21af45754003800600ec078805b15f203f405b89e480b700ec07888c315d6041c42b806f15ee19c48578d7d019d010e0148aff007605d40c88f3500b500ee01d805111862be407e8195017e010c0c68059085610e407b40bf81fa27948478af8807700ec05f8af9032a073457b8e6f0f8a3acc87289e4817f00ec4f28029001e2bfc02dcfc515f900ee46180fd031e02fc06b86e10076016c03b811915ee040c4008aea81af12dc0c780d701a202fc370806d0405041e001802b096e032c07a86490c8e168c2fd81cf0d222804136854f01f501b6089813302b5002e07d806d00150136025804d1dad03ce079849c81ff00ac02c40e581120ffa040c00b249a03e202cc0e5010200a402c4081810203360ca80608083069402040b38a5202ca009c0cd002502161d0808480170f0c00540fb8776002a07cc3bd001503d62c5800a80fb01f4005407780ee002a03dc07b001503ce1cc800a81e300244b640ef80122bd2076c00912ed03a6004885e81cf00244314025814e01e4084802481c7194c06fc259000903762c8800a81ab06fc0b340cb8866002a036c03f00da16b42a990611dad01b60368d830042072c16782b71b1e12cc06a406d807e018c1bb80210196037406f80e31dae154c090812505422ddc036825100122aa45528cd108461eca071c0e301be3eec1fb906081c70374065803f0042030c09240df807e08bc06e80cb048a19dc354827281bb39cc6c78d83095e008415b80dc8197360c010855700963b1c25780cb01bb0b3c06ac66904d1032e763803f0aae31840258d830cd212bc0ea86ab04d1031e063819914be00240ec40c7805200240e340bb9d12002a04bc42d0015025611380008067025404b8033032502de25484630f8e3c7446189a91fc20d1455381fd23362bfa04cc0990cd6000a04cc1cb0ba2041c015823f016e08ac00190ff013102de8b390ff192902d625e800a8167149415f81b6813303bc05b824e808314942d481b68003020c2d2852503e600045b680b505a200a405980bb00824fbc08f8099031e4eaa05dc4f7046e027a059c4ad016502d600080bb0052481405a40c5801203ac4bb940515e902ee000802906b902ce27784e1027900060f980830166169c116811d03e6020c0598e3b000102ce9ea82be805f087c0178004815f0d240b3405b826a016a019c03303cd023e06e808e813b0d5c4f5409783f607a40bd4095830a05340f2815c80b7016c151408d801201e435e897480471a740114089872a002a043c4b50015020601480e480ff1a148e681791cd901e6004896a80d3054c092404380122bfa01ec0fb008600f401580828087010c01e802b01f6076a021c43122a2132c02190a501aa02e201ed15100f200f4317843114de002c75792a903c100f603c858d086201e431780c51c76132c1fc839d14de18ec042803d00d101ce0d181a100e501e6015912e80e707ac10d800480d303ec0f94067802a2c3202ec07f0015015611182670a9a0252024d0552735011e14d8700806b19dc688403181620a6c1bc87951d21009622c8f80804716d40ea401b8d4e09040118204801f19ac0a3802480170024005802909ee027c00588bb056a003c4f0800b003600c40c788b7001600ac0108ae709ee2ba404f835520d6207478e90031e9a013a018c969001e2784573803506b600c4574403580162b74058800f13c22b9c063823302d21a8c0b7856d0e32194c88392bd087e2b82018c00b20d620747b38f1d26923e6c570401b95ce002c0148ae900362b92010c0af0469006e2838adc801f2b9c00580291f8a2ba2005c00f01fe04e445d800b031a2ba47e28003041e2b9a005c969001603fc89a8138801f006c759800e80371f14572800b048613fa007c0ff21ca04e2006c58d036a00d2005c00915c50016004800b126e001404e89ad03660674006818d09b6003c3e28eb300363c9c7db401b947a001404e80f8801f4e6c519400d800a02744d681b3147e06747e29127225228f400d81f8801700140d9809d135a26a41a2800b040e182c90d400b946a001404e89ad036604a420a918914e10016007800b027e00240028a35086244941a38087029231e2002c009001604fc002834701010016004800f086600147578a36800b002451983c9001a001451e8319001613ac033400f800a002451e84db0d7a28ca002c009001604fc006819d000a28c41a380870956003c51a83910042004c5c08049146d0086004800f146a002c0028a31068e067451983190422006e0668a36801f00240028149001604fc04383471462067463c84311466215c0098a36800b008400686d3213e136c00484f7033a28d42f58a33079218a4002809e8017002449b84b9001628ec519800f147a138c282819b08620d8c4d6400f801200340078009126e063c00d8a31063228cc7ae8a3705920de437083cf27de330a00dc009001628ec84f8a3d086624dc00680312061002e004893700160024519801b0d7a42b451e401b801a1b4c004842d146a28cc2f5801b00120034646907f147900c60c7800e801700245188429001a24dc18c8031031e26b40288009063228cc5188937001a1b4c1698177146e082c1bc8801198638e4081800b05220cbc0448c770ec20234905873923de3792018c009146628c436984f71e6a) (ReplayFast.packedGroup 6 0x3445f8187002a004c0634015801a0064077800b030e0324000400d801a005435e80c6802f322c000401580160004004801502064ba400d4015801a005400c84230002005c1bb803500160004004801b918e0ad200bc0b1062a20740008009202e1c7c3cd93c107ca007c019400b800200a400b800b00f204247e380ee80170004014801b01620034211843f0002005404380090d7a4f140cf80c70e321c7c32984e31ece1e6c3fa80230066036404b808900160ffc1fd85750bca4a8c02d40238792441c01183e6806741ac57f401b802a005c006801b01da13ac21f800120d61a9440e837b0f2603c400fc3c701b202ea00dc009002e20cc006800106b601540464015801a006c3298015002e0064019801f100201e4077812b00de1c5c0c440338012061c4b78b07095600940818259000a4c444a4834e804b04ac38b8fda803f0024081810904b225ac0b88004802b006c329800d002e000425684e11f66344408d8001095a13841c484d3002a030c0028d7d18f5006e00b800d003600740638025178d007600780008037000400d867725d2344408d82af0711006e00084e1095a183c27780c70d46006c05286bb0402205439086710701006e000860f0012023c09584ab00de11447d140198052000200bc001031e0034307907f079e4e745ee80d904fe0064243805e801b000402c816b0019005696f855700d1004600f80110172026a006c059002a00840068005002e045c07a4017805600040398117020d005602c8001096e4ce400a84970d06005c2c690af006e19c412481b1003603fc0598041173a4f540f9920703764f4a00dc0cb00fa3b5c07d4017802a125c25b8d7d03fe032c07a869301f600fc2d6804c802b12dc1d486991afa03d2003c2750389000600a8007003a00040754007802a00240338001800e000400d80c7022241ac16080d31039005605180070002005c1ad8014802f001c0518001003a006c06386a30432063402c8017087e040407380e90316139c2508e6f0e364c1c84e87c50f8e1f2408681050b7216dc32986550ec6163c78e823d02de0b04048808b066d007600380010036031c54990e506a6194c393853f0479005610c807e800f005400380da802b005c0048007155642dc4e740078036031c00b85350029000608180a3000e005408a8113002a085400488cb0146000405a816d0e323acc7b390e520d60404033813506b609ac342815f09ae02fa00ac01b0146002455580ad00a605ca000c001000f0054066400180120004010801700560164061800502e22bba000c0610146002400b84a30036031c6c28aab11960074002804f02a2001c000851505ea08fa000c00105b602ac0194001847607040e785a90001001e00d80a30012005c25180c71b0a2aac00e8061009e012400381bd0109001e0a8814f000a085425f823b046e025433781a703ea02140a88039000d01260308009002e128c00d80c71b0a2aac10a804f014612fc0ca80a100ae1a14024404f803a045c002401d80c2002400b84a30036031c6c28aab0146013c00e807503a20084171404f814612fc877846a803b018400480170946006c0638d85155601b400e80a30012232c00d80c7032a04d4068815f02ca02bc1a28b0d20d6207478e90031e9a4b0c027406d80c2028c00480170946006c0638d851556232c25f8027089a044c35181951ff60b040888b0d122a0634342805905322cec4aa81b523e9017e09a8457016a01b497f8159022a02e402f816280db04d422b80b500f601dc03680268037005c004801b013e0264555906516fa0402057c1352165027e00b8e6f0f8e3c7482b87c51d66005400480b70133006c91780a28037006c06a809900b2006c20f80171cde1f1475980150c1a4394075401b803600840048b0d013219ac52e810120d620744108f1d0e0e2bbc051813500b2085c80b80b10206096487987430009016e26584d903a9006e00b800900b6043c00d405b813e3c8400b401b81b62aac4e791291561005e02d8009002e07dc11840178012005c580801b015e096c05e40bf826e03ca05ec0af017a014e00480c702aa02949398aef00b21a140048aab00a60b0c3519173059620340e18763081a0ccc5f08af8817b02bc7f3811902aa029493986850ce2144c717823c815f002458680af0202027c7f38320815f050407040ad8012232c0c681728037002400b8b01015a0404057801b013d02be056810100123f9c0638fc500362c32056c0ad00123f9c06381191f32019c08882c10ce208f2056cf9901c101260048067015a41ac05e8f5b0305006e015801b018e1a8c872914f035a1c9c05482211e9a206c0ed4017802a002400b818713ce231c8478b07031a012402c4017802e033c015818d0132031c35180af02da05bc08180a901aa03043e287c70ec63d347c086b90ca616d40ed80bf044240ec19b40c189ce118c27f84690181035606a908f01dd02be04c80c70d46005427387191e3a1c8c75987c7102e118c27f86b908d2163c1ea80d5015e3f42067c059019e031c12d9061020605b478e87c7273605f2067c059019e3acc3e29160819f1a8c02c80cf0d7220545109160819f1acc00a800921ca027205fc02b025e076c11081d3066d02de87289ce805f0374017405b827e028a001c4f70052027c4618003056a))) (q (q (ReplayFast.packedGroup 4 0x6e1508047000200240214019802a000c0058001001206444938047003203c200bc0150006002c00080090282064449380790bc605fc04b80f0802b000400a84ad09c2002c00b811920f9005e00b801580160004004801513ce128c00d803d13ca278c20880b106f21e7c10888010ca601c408180de8037000400580030012005449389e710c2016400d8005036a030c04a8029001e27bc06380230412198c03282388047218401181150226040c06181b5043e01d401382250496020c05485b504de278a011c0c3036a025412c8663012608248f9401b8002006c00fc00f018d006e02c8009001600544f384a30d66006c3fc878b005a0de44f1401b8016002402c82b10aee10a404e862c802b0004014801514ba03ba00aca5d000200a4001800912ee2c1c0188801001e00ec08180c7007a0164053817101c5000e0058001001204fc0c880150006215c00d813b00523cd41908b0680370024005801b0002000c0148c8b13de040c012401b8006005405880010252322c0818e991fb5000e00a80b1001604fc0c880010012006400180291e6a102c1e480c701ee032c02c80c522721a7c13c8794803300f404b8059084603da00ac00b0012000409f819113c600a457a8f350641004e89583fa801b021c04480808017008400080090016) (ReplayFast.packedGroup 3 0xac3f8805880070a840018009003225aa003c01d002e012c00a80890002025c0438007001a01140098001007a0a0c13a83f9038a42b493e40078096363c00f8e3b000d007e0448001012e0fec07283d104ee45f40e2401d80020054043801d012e0224009828322560fe200ec01f003a031c011c02b00b2002c000800913c62bac0c0802901dd007e150800b0012008c015801f13ca01640058001003a031c3f8802901d5007e015805908460a840008015010e025c04480f9003e03ea011c2a100020054043801b007a025c044805901f203ec211801f80c6386438587fb000200f42ba805908460a8431685bd003d)) (q (ReplayFast.packedGroup 1 0x1c02c8001000a0ac4001806a800f005400181b5000e017401740078016064403040038006001c150800b00020024014800f0076031c011801b13de) (ReplayFast.packedGroup 0 0xc0288000800700840018005002a00040088106800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27793 : (runProg 6 (evenMask 217) (s27793,get4 s27793 0) p27793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h14 h16 h27 h29 h30 h46 h64 h72 h78 h87 h91 h92 h93 h96 h102 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s27793 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1015,Z5292,Z1015,Z1015⟩,⟨Z2048,(R Z6562 u92 92),Z2048,Z2048⟩,⟨(R u87 Z2823 87),(R Z7655 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z188 u72 72),Z4264,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u87 Z1183 87),(R Z5481 u102 102),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u107 Z2226 107),(R Z6901 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u43 (R u27 Z3019 27) 43)⟩,⟨⟨Z455,Z4676,Z455,Z455⟩,⟨Z1353,(R Z5774 u96 96),Z1353,Z1353⟩,⟨Z2476,(R (R Z7226 u64 64) u128 128),Z2476,Z2476⟩,Z3392⟩,⟨⟨Z756,Z5028,Z756,Z756⟩,⟨Z1771,(R (R Z6025 u64 64) u128 128),Z1771,Z1771⟩,⟨(R u124 Z2662 124),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,Z5321,Z1042,Z1042⟩,⟨(R u8 Z2064 8),(R (R Z6628 u64 64) u128 128),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2856,(R Z7697 u30 30),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z232 65),Z4348,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,Z5508,Z1201,Z1201⟩,⟨(R u43 Z2243 43),(R (R Z6945 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z508 u78 78),Z4720,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1418 27),Z5801,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u113 Z2512 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5050,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,(R Z6198 u30 30),Z1837,Z1837⟩,⟨(R u49 Z2700 49),Z7429,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4102,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z5384,Z1114,Z1114⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6722 u30 30),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z2888 u128 128),(R (R (R Z7775 u30 30) u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R Z4560 u96 96) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1254,(R Z5628 u102 102),Z1254,Z1254⟩,⟨(R u45 Z2306 45),Z7018,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3191⟩,⟨⟨Z579,Z4950,Z579,Z579⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),(R Z5828 u102 102),(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,⟨(R u49 Z2531 49),(R Z7326 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3510⟩,⟨⟨Z930,Z5213,Z930,Z930⟩,⟨Z1887,Z6342,Z1887,Z1887⟩,⟨Z2750,(R (R Z7467 u64 64) u128 128),Z2750,Z2750⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4214 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,Z5438,Z1139,Z1139⟩,⟨Z2203,Z6794,Z2203,Z2203⟩,⟨(R u124 Z2975 124),Z7843,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4624 u102 102),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1321,(R Z5755 u96 96),Z1321,Z1321⟩,⟨(R u109 Z2356 109),(R Z7129 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3252⟩,⟨⟨(R Z617 u92 92),Z4986,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5862,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2600,(R (R Z7356 u16 16) u92 92),Z2600,Z2600⟩,Z3581⟩,⟨⟨Z994,(R Z5268 u96 96),Z994,Z994⟩,⟨Z1959,(R (R Z6490 u64 64) u128 128),Z1959,Z1959⟩,⟨(R Z2785 u102 102),Z7543,(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1021,Z5299,Z1021,Z1021⟩,⟨Z2052,(R Z6578 u30 30),Z2052,Z2052⟩,⟨(R u87 Z2831 87),Z7673,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z193 u72 72),Z4292,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u87 Z1187 87),(R Z5487 u102 102),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2230 107),(R (R Z6916 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u14 Z472 14),Z4688,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1357 u92 92),(R Z5779 u96 96),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2484 u128 128),(R Z7239 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3397⟩,⟨⟨Z774,(R Z5034 u102 102),Z774,Z774⟩,⟨(R Z1780 u102 102),Z6102,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u124 Z2669 124),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4056,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1078,(R Z5342 u96 96),Z1078,Z1078⟩,⟨(R u8 Z2068 8),Z6658,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2864 u64 64),(R (R Z7732 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z247,Z4368,Z247,Z247⟩,⟨Z1216,(R Z5611 u96 96),Z1216,Z1216⟩,⟨(R u43 Z2249 43),Z6967,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u43 Z519 43),(R Z4929 u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1425,Z5807,Z1425,Z1425⟩,⟨(R u113 Z2517 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3463⟩,⟨⟨Z883,Z5193,Z883,Z883⟩,⟨Z1862,(R Z6250 u16 16),Z1862,Z1862⟩,⟨(R u113 Z2714 113),(R Z7435 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,(R Z5392 u102 102),Z1124,Z1124⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6739 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2892 u128 128),(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u8 Z305 8),(R Z4568 u96 96),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R Z1301 u91 91) u93 93),Z5637,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u109 Z2314 109),(R (R Z7030 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z590 u16 16),Z4957,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1575 29),(R Z5834 u102 102),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2551 113),(R (R Z7334 u16 16) u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3524⟩,⟨⟨Z934,Z5218,Z934,Z934⟩,⟨(R u45 Z1892 45),(R Z6366 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2759,(R Z7502 u92 92),Z2759,Z2759⟩,Z3760⟩⟩,⟨⟨⟨Z149,(R Z4224 u102 102),Z149,Z149⟩,⟨Z1144,(R Z5466 u96 96),Z1144,Z1144⟩,⟨(R u43 Z2210 43),(R (R Z6828 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u8 Z365 8),(R Z4634 u102 102),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1328 u30 30),(R Z5760 u96 96),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7173 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R Z5012 u96 96),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5871,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3596⟩,⟨⟨Z998,(R Z5272 u96 96),Z998,Z998⟩,⟨(R Z1969 u46 46),Z6502,(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2793,Z7574,Z2793,Z2793⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1028,Z5305,Z1028,Z1028⟩,⟨(R u8 Z2056 8),(R Z6594 u30 30),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2841,Z7678,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z201 1),Z4296,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1191 87),Z5494,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2235 107),(R Z6926 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨Z483,Z4702,Z483,Z483⟩,⟨(R u27 Z1364 27),(R Z5785 u96 96),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u49 Z2495 49),(R Z7255 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3432⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),Z5040,(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨(R u43 Z1789 43),Z6138,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2674 124),(R Z7401 u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4072,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1098,(R Z5373 u96 96),Z1098,Z1098⟩,⟨Z2083,(R (R Z6686 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2869,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z4444,(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨(R u8 Z1220 8),(R Z5616 u96 96),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6981 u64 64) u128 128),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R Z3153 u93 93)⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4935,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u29 Z1477 29),(R Z5817 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2521 113),(R Z7305 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3488⟩,⟨⟨Z907,(R Z5200 u102 102),Z907,Z907⟩,⟨Z1875,Z6294,Z1875,Z1875⟩,⟨(R u113 Z2726 113),(R Z7445 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4190,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1130,Z5403,Z1130,Z1130⟩,⟨Z2171,(R Z6767 u16 16),Z2171,Z2171⟩,⟨Z2942,(R (R Z7814 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u87 Z340 87),(R Z4576 u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1306 u91 91) u93 93),Z5643,(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u109 Z2320 109),(R Z7056 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3210 u128 128)⟩,⟨⟨Z602,Z4961,Z602,Z602⟩,⟨Z1582,Z5841,Z1582,Z1582⟩,⟨(R u113 Z2555 113),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3546⟩,⟨⟨(R u87 Z968 87),Z5238,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 Z1931 109),Z6382,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2771,(R (R Z7522 u30 30) u92 92),Z2771,Z2771⟩,Z3764⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4234,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1175 87),(R Z5471 u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u43 Z2216 43),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u124 Z2988 124)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4646 u102 102),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1339,(R (R Z5764 u96 96) u102 102),Z1339,Z1339⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7180 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3322⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R Z5016 u96 96),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5986,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2617 113),(R Z7371 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3616⟩,⟨⟨Z1002,Z5279,Z1002,Z1002⟩,⟨Z2020,Z6522,Z2020,Z2020⟩,⟨(R Z2810 u23 23),(R (R Z7611 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1037 u92 92),Z5312,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2060,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2060,Z2060⟩,⟨Z2847,(R (R Z7687 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z225 65),(R Z4329 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1195 87),Z5501,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2239 107),Z6933,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩,⟨⟨Z501,Z4716,Z501,Z501⟩,⟨(R u27 Z1385 27),(R Z5791 u102 102),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u113 Z2508 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3451⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5045,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1819 107),Z6178,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2687 49),(R Z7414 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4090 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,(R Z5377 u96 96),Z1105,Z1105⟩,⟨(R (R Z2099 u72 72) u102 102),Z6702,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2878,(R (R (R Z7753 u64 64) u92 92) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4468,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u87 Z1231 87),Z5624,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2275 107),(R Z7005 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R u107 Z551 107),(R Z4944 u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 (R Z1492 u13 13) 29),(R Z5823 u102 102),(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u49 Z2527 49),(R (R Z7311 u16 16) u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3498⟩,⟨⟨Z922,Z5206,Z922,Z922⟩,⟨Z1882,Z6318,Z1882,Z1882⟩,⟨Z2745,(R Z7456 u30 30),Z2745,Z2745⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4202,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1134,Z5413,Z1134,Z1134⟩,⟨(R Z2178 u46 46),Z6781,(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z2965,Z7833,Z2965,Z2965⟩⟩,⟨⟨(R u87 Z346 87),(R Z4588 u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1311,Z5649,Z1311,Z1311⟩,⟨(R u109 Z2325 109),Z7088,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z613,(R Z4981 u96 96),Z613,Z613⟩,⟨(R u27 Z1591 27),Z5855,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2575,(R Z7347 u16 16),Z2575,Z2575⟩,Z3570⟩,⟨⟨Z990,Z5242,Z990,Z990⟩,⟨Z1949,(R (R Z6398 u64 64) u128 128),Z1949,Z1949⟩,⟨(R Z2781 u102 102),(R Z7531 u30 30),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3791⟩⟩,⟨⟨⟨Z181,Z4246,Z181,Z181⟩,⟨(R u87 Z1179 87),Z5476,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u43 Z2222 43),(R (R Z6873 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2997⟩,⟨⟨(R u1 Z414 1),Z4660,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,(R Z5769 u96 96),Z1343,Z1343⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z7192 u92 92),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3328⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5023,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1742,Z6002,Z1742,Z1742⟩,⟨(R Z2650 u60 60),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3620⟩,⟨⟨Z1006,(R Z5286 u102 102),Z1006,Z1006⟩,⟨Z2043,(R Z6542 u92 92),Z2043,Z2043⟩,⟨Z2818,(R Z7647 u92 92),Z2818,Z2818⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3849,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1016,Z5296,Z1016,Z1016⟩,⟨Z2049,(R (R (R Z6566 u64 64) u92 92) u128 128),Z2049,Z2049⟩,⟨Z2827,(R Z7656 u30 30),Z2827,Z2827⟩⟩,⟨⟨(R Z189 u72 72),(R Z4274 u96 96),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1184 87),(R Z5482 u102 102),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u107 Z2227 107),Z6906,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z459,Z4680,Z459,Z459⟩,⟨(R Z1354 u92 92),(R Z5775 u96 96),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2479,(R Z7229 u30 30),Z2479,Z2479⟩,Z3393⟩,⟨⟨Z758,(R Z5030 u102 102),Z758,Z758⟩,⟨Z1772,(R (R Z6026 u64 64) u128 128),Z1772,Z1772⟩,⟨(R u124 Z2663 124),(R Z7392 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1065 u23 23),Z5322,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u8 Z2065 8),Z6634,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2859,(R Z7699 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z237 65),Z4352,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1212,(R Z5608 u96 96),Z1212,Z1212⟩,⟨(R u43 Z2244 43),(R (R Z6958 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z510 u78 78),Z4732,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1419 27),Z5802,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u113 Z2513 113),(R Z7293 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3458⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5052,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1850,Z6214,Z1850,Z1850⟩,⟨(R u113 Z2708 113),Z7430,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4104,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1121 u30 30),Z5386,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6725,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2889,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨Z300,(R Z4562 u96 96),Z300,Z300⟩,⟨(R u29 (R u27 Z1255 27) 29),(R Z5630 u102 102),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u45 Z2307 45),(R (R Z7021 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3202⟩,⟨⟨(R Z586 u16 16),Z4951,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z5830 u102 102),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u49 Z2532 49),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3517⟩,⟨⟨Z931,(R Z5214 u102 102),Z931,Z931⟩,⟨Z1888,(R (R Z6346 u64 64) u128 128),Z1888,Z1888⟩,⟨Z2754,(R (R Z7478 u64 64) u128 128),Z2754,Z2754⟩,Z3756⟩⟩,⟨⟨⟨Z141,(R Z4215 u96 96),Z141,Z141⟩,⟨Z1140,Z5442,Z1140,Z1140⟩,⟨Z2204,Z6801,Z2204,Z2204⟩,(R u124 Z2976 124)⟩,⟨⟨(R u8 Z359 8),(R Z4626 u102 102),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1322,(R Z5756 u96 96),Z1322,Z1322⟩,⟨(R u109 Z2358 109),(R Z7139 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u109 Z657 109),Z4987,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5864,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2602 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3589⟩,⟨⟨Z995,(R (R Z5269 u96 96) u102 102),Z995,Z995⟩,⟨Z1962,(R Z6494 u92 92),Z1962,Z1962⟩,⟨(R Z2786 u102 102),(R (R Z7545 u64 64) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1022,Z5301,Z1022,Z1022⟩,⟨(R u8 Z2053 8),(R Z6582 u30 30),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u87 Z2833 87),Z7674,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z194,Z4293,Z194,Z194⟩,⟨(R u87 Z1188 87),Z5488,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2232 107),(R Z6920 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z475,Z4692,Z475,Z475⟩,⟨(R Z1359 u92 92),(R Z5781 u96 96),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2485 u128 128),Z7246,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3399⟩,⟨⟨Z775,(R Z5035 u102 102),Z775,Z775⟩,⟨Z1781,Z6110,Z1781,Z1781⟩,⟨(R u124 Z2671 124),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4058,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1093 u93 93),Z5347,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u8 Z2069 8),(R (R Z6670 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2865 u64 64),(R (R Z7733 u30 30) u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),(R Z4430 u96 96),(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨(R u8 Z1217 8),(R Z5612 u96 96),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u43 Z2251 43),(R Z6973 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4931,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1427,Z5809,Z1427,Z1427⟩,⟨(R u113 Z2518 113),(R Z7299 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3464⟩,⟨⟨Z904,Z5195,Z904,Z904⟩,⟨Z1863,(R (R Z6257 u16 16) u30 30),Z1863,Z1863⟩,⟨(R u113 Z2718 113),Z7442,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4117,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1126,(R Z5395 u102 102),Z1126,Z1126⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6747 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2902 49),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u8 Z307 8),(R Z4570 u96 96),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R (R Z1302 u91 91) u93 93),Z5638,(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u109 Z2315 109),(R (R Z7033 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z591 u16 16),(R Z4958 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1576 29),(R Z5837 u102 102),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2552 113),(R Z7338 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3525⟩,⟨⟨Z936,Z5220,Z936,Z936⟩,⟨(R u45 Z1899 45),Z6370,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2762,(R Z7503 u30 30),Z2762,Z2762⟩,Z3761⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4228,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1145,(R Z5467 u96 96),Z1145,Z1145⟩,⟨(R u43 Z2212 43),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 Z2985 124)⟩,⟨⟨(R u8 Z366 8),(R Z4636 u102 102),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1330 u30 30),(R (R Z5761 u96 96) u102 102),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7174 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3263⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R Z5013 u96 96) u102 102),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5958,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2613 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3613⟩,⟨⟨Z999,(R Z5273 u96 96),Z999,Z999⟩,⟨Z1996,Z6506,Z1996,Z1996⟩,⟨Z2795,(R Z7589 u92 92),Z2795,Z2795⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1031,Z5306,Z1031,Z1031⟩,⟨Z2057,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2057,Z2057⟩,⟨Z2843,Z7679,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z206 1),Z4309,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1192 87),Z5495,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2236 107),(R Z6928 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩,⟨⟨Z488,Z4704,Z488,Z488⟩,⟨(R u27 Z1365 27),(R Z5788 u96 96),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u49 Z2505 49),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3433⟩,⟨⟨(R (R Z826 u78 78) u96 96),Z5041,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u43 Z1804 43),Z6158,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2677,Z7406,Z2677,Z2677⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4082 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1099,(R (R Z5374 u96 96) u102 102),Z1099,Z1099⟩,⟨Z2092,Z6690,Z2092,Z2092⟩,⟨Z2872,(R Z7744 u92 92),Z2872,Z2872⟩⟩,⟨⟨(R u8 Z263 8),Z4448,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u8 Z1221 8),(R Z5617 u102 102),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u107 Z2272 107),(R Z6993 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3158⟩,⟨⟨(R u107 Z542 107),Z4936,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),(R Z5818 u102 102),(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u49 Z2523 49),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3489⟩,⟨⟨Z908,Z5202,Z908,Z908⟩,⟨Z1876,Z6306,Z1876,Z1876⟩,⟨Z2731,(R Z7448 u92 92),Z2731,Z2731⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4192,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1131,Z5408,Z1131,Z1131⟩,⟨Z2175,(R (R Z6769 u16 16) u92 92),Z2175,Z2175⟩,⟨Z2946,(R (R Z7816 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z341,(R Z4582 u96 96),Z341,Z341⟩,⟨Z1307,Z5645,Z1307,Z1307⟩,⟨(R u109 Z2322 109),(R Z7060 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3211⟩,⟨⟨Z604,Z4962,Z604,Z604⟩,⟨(R u29 (R u27 Z1584 27) 29),Z5843,(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,⟨(R u113 Z2556 113),(R (R Z7343 u16 16) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3547⟩,⟨⟨(R u87 Z969 87),(R Z5239 u102 102),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u109 Z1936 109),Z6386,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2773,(R Z7523 u92 92),Z2773,Z2773⟩,Z3765⟩⟩,⟨⟨⟨Z161,Z4236,Z161,Z161⟩,⟨(R u87 Z1176 87),(R Z5472 u96 96),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u43 Z2217 43),(R (R Z6862 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2989⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4648 u102 102),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1340,(R (R Z5766 u96 96) u102 102),Z1340,Z1340⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7186 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3324⟩,⟨⟨(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R Z5017 u96 96),(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5990 u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2626,(R Z7373 u16 16),Z2626,Z2626⟩,Z3617⟩,⟨⟨Z1003,Z5281,Z1003,Z1003⟩,⟨Z2021,Z6526,Z2021,Z2021⟩,⟨Z2815,(R (R Z7642 u64 64) u128 128),Z2815,Z2815⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1038,Z5314,Z1038,Z1038⟩,⟨Z2061,Z6614,Z2061,Z2061⟩,⟨Z2850,(R Z7689 u92 92),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z226 65),(R Z4330 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1196 87),Z5502,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2240 107),Z6934,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩,⟨⟨Z505,Z4717,Z505,Z505⟩,⟨(R u27 Z1414 27),(R Z5792 u102 102),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u113 Z2509 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5046,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1827 107),Z6186,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2688 49),Z7419,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4092 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,(R Z5378 u96 96),Z1107,Z1107⟩,⟨(R Z2100 u72 72),(R (R Z6706 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2879,(R (R (R Z7758 u64 64) u92 92) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4554 u96 96),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u87 Z1234 87),(R Z5625 u102 102),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨(R u107 Z556 107),Z4946,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1563,(R Z5824 u102 102),Z1563,Z1563⟩,⟨(R u49 Z2528 49),(R Z7315 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3500⟩,⟨⟨Z923,Z5207,Z923,Z923⟩,⟨Z1884,Z6330,Z1884,Z1884⟩,⟨Z2746,(R Z7457 u30 30),Z2746,Z2746⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4203,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1135,Z5414,Z1135,Z1135⟩,⟨Z2199,(R Z6784 u30 30),Z2199,Z2199⟩,⟨(R Z2970 u60 60),Z7834,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4592 u102 102),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1315,Z5652,Z1315,Z1315⟩,⟨(R u109 Z2326 109),Z7107,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z614 u92 92),(R Z4983 u102 102),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u87 Z1618 87),Z5856,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2576 49),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3572⟩,⟨⟨Z991,Z5243,Z991,Z991⟩,⟨Z1953,(R (R Z6446 u64 64) u128 128),Z1953,Z1953⟩,⟨Z2782,(R Z7534 u30 30),Z2782,Z2782⟩,Z3793⟩⟩,⟨⟨⟨Z182,Z4248,Z182,Z182⟩,⟨(R u87 Z1180 87),Z5477,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2223 43),(R (R Z6877 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2999⟩,⟨⟨(R u65 Z434 65),Z4668,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,(R Z5770 u96 96),Z1350,Z1350⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z7193 u30 30),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3337⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5024,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1754,Z6010,Z1754,Z1754⟩,⟨Z2651,(R Z7385 u16 16),Z2651,Z2651⟩,Z3632⟩,⟨⟨Z1007,(R Z5288 u102 102),Z1007,Z1007⟩,⟨Z2044,(R Z6550 u92 92),Z2044,Z2044⟩,⟨(R u87 Z2820 87),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1018,Z5297,Z1018,Z1018⟩,⟨Z2050,(R Z6570 u30 30),Z2050,Z2050⟩,⟨(R u87 Z2828 87),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4276 u96 96),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1185 87),(R Z5484 u102 102),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u107 Z2228 107),(R Z6908 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u14 Z466 14),Z4685,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1355 u92 92),(R Z5777 u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2482 u128 128),(R (R Z7237 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3394⟩,⟨⟨Z772,(R Z5031 u102 102),Z772,Z772⟩,⟨(R Z1778 u102 102),(R Z6037 u16 16),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u124 Z2665 124),(R Z7393 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1071 87),Z5325,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2066,Z6638,Z2066,Z2066⟩,⟨(R Z2861 u64 64),(R Z7703 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z239 65),Z4354,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u8 Z1213 8),(R (R Z5609 u96 96) u102 102),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u43 Z2246 43),Z6959,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z511 u78 78),Z4921,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1421 27),Z5803,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u113 Z2515 113),(R Z7295 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5053,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1858,Z6218,Z1858,Z1858⟩,⟨(R u113 Z2712 113),(R (R Z7433 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4106,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1122,Z5389,Z1122,Z1122⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6730 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2890 u128 128),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u8 Z302 8),(R Z4564 u96 96),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u29 (R u27 Z1266 27) 29),(R Z5631 u102 102),(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨(R u45 Z2309 45),Z7023,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3203⟩,⟨⟨(R Z587 u16 16),Z4953,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1572,(R Z5831 u102 102),Z1572,Z1572⟩,⟨(R u113 Z2549 113),(R Z7332 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3519⟩,⟨⟨Z932,Z5216,Z932,Z932⟩,⟨Z1889,Z6358,Z1889,Z1889⟩,⟨Z2756,(R (R Z7485 u64 64) u128 128),Z2756,Z2756⟩,Z3758⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4216 u96 96),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1142,(R Z5464 u96 96),Z1142,Z1142⟩,⟨Z2205,(R Z6820 u30 30),Z2205,Z2205⟩,Z2978⟩,⟨⟨(R u8 Z360 8),(R Z4628 u102 102),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1323,(R Z5757 u96 96),Z1323,Z1323⟩,⟨(R u109 Z2361 109),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u109 Z659 109),Z4989,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5865,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2603 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3591⟩,⟨⟨Z996,(R Z5270 u96 96),Z996,Z996⟩,⟨(R Z1965 u46 46),(R Z6497 u30 30),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2787,(R (R Z7551 u64 64) u128 128),Z2787,Z2787⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,Z5302,Z1025,Z1025⟩,⟨Z2054,(R Z6586 u30 30),Z2054,Z2054⟩,⟨Z2834,Z7675,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z195 1),Z4294,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1189 87),Z5490,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2233 107),(R Z6924 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u14 Z477 14),Z4694,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u27 Z1361 27),(R Z5782 u96 96),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R Z2486 u128 128),(R (R Z7247 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3415⟩,⟨⟨Z776,Z5037,Z776,Z776⟩,⟨(R Z1782 u102 102),Z6114,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u124 Z2672 124),Z7398,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4060,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,Z5348,Z1095,Z1095⟩,⟨Z2080,Z6678,Z2080,Z2080⟩,⟨(R Z2866 u64 64),(R (R Z7736 u30 30) u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),(R Z4432 u96 96),(R u14 (R u8 Z258 8) 14),(R u14 (R u8 Z258 8) 14)⟩,⟨(R u8 Z1218 8),(R Z5613 u96 96),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u107 Z2269 107),Z6974,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u43 Z525 43),Z4932,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1430,Z5810,Z1430,Z1430⟩,⟨(R u113 Z2519 113),(R Z7301 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3465⟩,⟨⟨Z905,(R Z5198 u96 96),Z905,Z905⟩,⟨Z1869,(R Z6270 u16 16),Z1869,Z1869⟩,⟨(R u113 Z2719 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3710⟩⟩,⟨⟨⟨Z88,Z4119,Z88,Z88⟩,⟨Z1127,(R Z5396 u102 102),Z1127,Z1127⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6755 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4572 u96 96),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1304 u91 91),Z5639,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2316 109),(R (R Z7035 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z592,Z4959,Z592,Z592⟩,⟨(R u27 Z1578 27),Z5838,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2553 113),(R Z7339 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3531⟩,⟨⟨(R u27 Z945 27),Z5221,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1913,Z6374,Z1913,Z1913⟩,⟨Z2764,Z7507,Z2764,Z2764⟩,Z3762⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4230,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1146,(R Z5468 u96 96),Z1146,Z1146⟩,⟨(R u43 Z2213 43),(R Z6850 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u8 Z369 8),(R Z4642 u102 102),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1333 u30 30),(R (R Z5762 u96 96) u102 102),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7177 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3318⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R Z5014 u96 96),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5962,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z7364 u16 16) u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3614⟩,⟨⟨Z1000,(R Z5275 u96 96),Z1000,Z1000⟩,⟨Z2017,Z6514,Z2017,Z2017⟩,⟨Z2801,(R Z7601 u30 30),Z2801,Z2801⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1034,Z5308,Z1034,Z1034⟩,⟨(R u8 Z2058 8),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2844,Z7682,Z2844,Z2844⟩⟩,⟨⟨(R u1 Z213 1),Z4311,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1193 87),Z5498,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2237 107),(R Z6929 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩,⟨⟨Z499,Z4708,Z499,Z499⟩,⟨(R u27 Z1382 27),(R Z5789 u102 102),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u113 Z2506 113),(R Z7259 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3434⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),Z5042,(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨(R u107 Z1815 107),(R (R Z6166 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2681,(R (R Z7410 u64 64) u128 128),Z2681,Z2681⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4084 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1101,(R Z5375 u96 96),Z1101,Z1101⟩,⟨(R (R Z2097 u72 72) u102 102),Z6694,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2873,(R Z7745 u92 92),Z2873,Z2873⟩⟩,⟨⟨(R u14 Z267 14),Z4450,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1223 u23 23),Z5619,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2273 107),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u107 Z545 107),Z4937,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),(R Z5819 u102 102),(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u49 Z2524 49),(R Z7308 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3491⟩,⟨⟨Z920,Z5203,Z920,Z920⟩,⟨Z1879,(R Z6310 u92 92),Z1879,Z1879⟩,⟨Z2734,(R Z7451 u92 92),Z2734,Z2734⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4194,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1132,Z5410,Z1132,Z1132⟩,⟨(R Z2176 u46 46),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨Z2952,(R (R Z7822 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u87 Z342 87),(R Z4584 u96 96),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1309,Z5646,Z1309,Z1309⟩,⟨(R u109 Z2323 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z609,Z4964,Z609,Z609⟩,⟨(R u29 (R u27 Z1585 27) 29),Z5845,(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,⟨(R u113 Z2557 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3563⟩,⟨⟨(R Z986 u91 91),Z5240,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1946,Z6390,Z1946,Z1946⟩,⟨Z2775,(R Z7526 u92 92),Z2775,Z2775⟩,Z3769⟩⟩,⟨⟨⟨Z175,Z4238,Z175,Z175⟩,⟨(R u87 Z1177 87),(R Z5473 u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u43 Z2218 43),Z6863,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2990⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4652,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1341,(R (R Z5767 u96 96) u102 102),Z1341,Z1341⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3325⟩,⟨⟨Z724,(R Z5019 u96 96),Z724,Z724⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5994 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2628,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2628,Z2628⟩,Z3618⟩,⟨⟨Z1004,Z5283,Z1004,Z1004⟩,⟨Z2032,(R (R Z6530 u64 64) u128 128),Z2032,Z2032⟩,⟨Z2816,(R (R Z7643 u30 30) u92 92),Z2816,Z2816⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1039 u92 92),(R Z5317 u96 96),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u8 Z2062 8),Z6618,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2852,(R Z7695 u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z227 65),(R Z4332 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1197 87),Z5504,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2241 107),(R Z6937 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3105⟩,⟨⟨(R Z506 u78 78),Z4718,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u27 Z1415 27),(R Z5794 u102 102),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u113 Z2510 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3454⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5047,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1828 107),Z6190,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2693 49),(R Z7424 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4096,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R Z5380 u96 96),Z1108,Z1108⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z6715 u16 16),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2882,(R (R (R Z7768 u64 64) u92 92) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z4556 u96 96),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1240,(R Z5626 u102 102),Z1240,Z1240⟩,⟨(R u107 Z2277 107),Z7009,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨(R Z559 u91 91),Z4947,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),(R Z5826 u102 102),(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,⟨(R u49 Z2529 49),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3501⟩,⟨⟨Z926,Z5209,Z926,Z926⟩,⟨Z1885,Z6334,Z1885,Z1885⟩,⟨Z2748,(R Z7459 u30 30),Z2748,Z2748⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4204,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1136,(R Z5433 u96 96),Z1136,Z1136⟩,⟨Z2201,Z6788,Z2201,Z2201⟩,⟨(R Z2972 u60 60),Z7837,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u8 Z354 8),Z4596,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1316,(R (R Z5753 u96 96) u102 102),Z1316,Z1316⟩,⟨(R u109 Z2327 109),(R Z7109 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3237⟩,⟨⟨(R Z615 u92 92),Z4984,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R (R Z1621 u91 91) u93 93) u96 96),Z5858,(R (R (R Z1621 u91 91) u93 93) u96 96),(R (R (R Z1621 u91 91) u93 93) u96 96)⟩,⟨(R u49 Z2579 49),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3574⟩,⟨⟨Z992,Z5245,Z992,Z992⟩,⟨Z1955,Z6450,Z1955,Z1955⟩,⟨(R Z2783 u102 102),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3794⟩⟩,⟨⟨⟨Z183,Z4250,Z183,Z183⟩,⟨(R u87 Z1181 87),Z5479,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2224 43),(R Z6885 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u65 Z437 65),Z4672,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1351,(R Z5772 u96 96),Z1351,Z1351⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z7200,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3339⟩,⟨⟨(R Z749 u16 16),Z5025,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1755,Z6014,Z1755,Z1755⟩,⟨(R u124 Z2659 124),(R Z7388 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3635⟩,⟨⟨Z1008,(R Z5290 u102 102),Z1008,Z1008⟩,⟨Z2046,(R Z6554 u92 92),Z2046,Z2046⟩,⟨Z2821,(R Z7652 u30 30),Z2821,Z2821⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1019,Z5298,Z1019,Z1019⟩,⟨Z2051,(R Z6574 u30 30),Z2051,Z2051⟩,⟨Z2830,(R (R Z7666 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R Z192 u72 72),(R Z4284 u102 102),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u87 Z1186 87),(R Z5486 u102 102),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u107 Z2229 107),Z6911,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u14 Z471 14),Z4687,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R Z1356 u92 92),(R Z5778 u96 96),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2483,(R Z7238 u92 92),Z2483,Z2483⟩,Z3395⟩,⟨⟨Z773,(R Z5032 u102 102),Z773,Z773⟩,⟨(R Z1779 u102 102),(R Z6066 u30 30),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u124 Z2668 124),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4054,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1072 87),Z5326,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u8 Z2067 8),(R (R Z6650 u64 64) u128 128),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2863,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨Z244,Z4356,Z244,Z244⟩,⟨(R u8 Z1215 8),(R Z5610 u96 96),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u43 Z2247 43),(R Z6962 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3134 109)⟩,⟨⟨Z512,(R Z4927 u96 96),Z512,Z512⟩,⟨Z1424,Z5806,Z1424,Z1424⟩,⟨(R u113 Z2516 113),(R Z7296 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3462⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5056,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1859,Z6222,Z1859,Z1859⟩,⟨(R u113 Z2713 113),(R Z7434 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4108,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1123,(R Z5391 u102 102),Z1123,Z1123⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2891 u128 128),(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u8 Z304 8),(R Z4566 u96 96),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5634,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R Z7026 u64 64) u128 128),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z588 u16 16),(R Z4956 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 (R u27 Z1573 27) 29),(R Z5833 u102 102),(R u29 (R u27 Z1573 27) 29),(R u29 (R u27 Z1573 27) 29)⟩,⟨(R u113 Z2550 113),(R (R Z7333 u16 16) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3521⟩,⟨⟨Z933,Z5217,Z933,Z933⟩,⟨Z1890,(R Z6362 u92 92),Z1890,Z1890⟩,⟨Z2757,(R (R Z7488 u64 64) u128 128),Z2757,Z2757⟩,Z3759⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4220,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1143,(R (R Z5465 u96 96) u102 102),Z1143,Z1143⟩,⟨Z2206,Z6824,Z2206,Z2206⟩,(R u124 Z2983 124)⟩,⟨⟨(R u8 Z363 8),(R Z4632 u102 102),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1327,(R Z5759 u96 96),Z1327,Z1327⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7151 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4990,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5868,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2604 113),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3595⟩,⟨⟨Z997,(R Z5271 u96 96),Z997,Z997⟩,⟨(R Z1967 u46 46),(R Z6498 u30 30),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2789,(R Z7569 u30 30),Z2789,Z2789⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1027,Z5303,Z1027,Z1027⟩,⟨Z2055,(R Z6590 u30 30),Z2055,Z2055⟩,⟨Z2840,(R (R Z7677 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z200 1),Z4295,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1190 87),Z5492,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2234 107),(R Z6925 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u14 Z478 14),Z4696,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u27 Z1362 27),(R Z5784 u96 96),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u49 Z2493 49),(R (R Z7248 u30 30) u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3420⟩,⟨⟨Z810,Z5038,Z810,Z810⟩,⟨Z1784,Z6126,Z1784,Z1784⟩,⟨Z2673,Z7399,Z2673,Z2673⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4064,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1096,Z5351,Z1096,Z1096⟩,⟨Z2081,Z6682,Z2081,Z2081⟩,⟨Z2867,(R (R Z7739 u30 30) u92 92),Z2867,Z2867⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z4442,(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨Z1219,(R Z5615 u96 96),Z1219,Z1219⟩,⟨(R u107 Z2270 107),Z6978,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4933,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R Z1439 u60 60),Z5816,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u113 Z2520 113),(R Z7302 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3467⟩,⟨⟨Z906,Z5199,Z906,Z906⟩,⟨Z1873,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1873,Z1873⟩,⟨(R u113 Z2720 113),(R (R Z7444 u30 30) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4120,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,Z5399,Z1128,Z1128⟩,⟨Z2155,Z6757,Z2155,Z2155⟩,⟨(R u113 Z2934 113),(R (R Z7802 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z326 u23 23),(R Z4574 u96 96),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R Z1305 u93 93),Z5642,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u109 Z2317 109),(R (R Z7036 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3209⟩,⟨⟨Z596,Z4960,Z596,Z596⟩,⟨(R u27 Z1579 27),Z5839,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2554 113),(R Z7340 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3545⟩,⟨⟨(R Z959 u23 23),(R Z5237 u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1930 109),Z6378,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2769,(R (R Z7511 u64 64) u128 128),Z2769,Z2769⟩,Z3763⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4232,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1147,(R Z5469 u96 96),Z1147,Z1147⟩,⟨(R u43 Z2214 43),(R Z6851 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u8 Z372 8),(R Z4644 u102 102),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1338,(R (R Z5763 u96 96) u102 102),Z1338,Z1338⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7178 u16 16) u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3321⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R Z5015 u96 96),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5974,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2616 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3615⟩,⟨⟨Z1001,(R Z5276 u96 96),Z1001,Z1001⟩,⟨Z2018,Z6518,Z2018,Z2018⟩,⟨Z2804,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2804,Z2804⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1036 u92 92),Z5309,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u8 Z2059 8),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2846,(R (R Z7684 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z221 65),Z4312,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1194 87),Z5499,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2238 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨Z500,Z4714,Z500,Z500⟩,⟨(R u27 Z1383 27),(R Z5790 u102 102),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u113 Z2507 113),(R Z7263 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3439⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),Z5043,(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨(R u107 Z1818 107),Z6174,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2682 49),Z7411,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4088,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1102,(R Z5376 u96 96),Z1102,Z1102⟩,⟨(R (R Z2098 u72 72) u102 102),(R (R Z6698 u64 64) u128 128),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2876,(R (R (R Z7747 u64 64) u92 92) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4452,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u87 Z1228 87),Z5623,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7003 u30 30),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R u107 Z547 107),(R Z4942 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),(R Z5821 u102 102),(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u49 Z2526 49),(R (R Z7310 u16 16) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3496⟩,⟨⟨Z921,Z5204,Z921,Z921⟩,⟨Z1880,(R Z6314 u30 30),Z1880,Z1880⟩,⟨Z2736,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2736,Z2736⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4196,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1133,Z5411,Z1133,Z1133⟩,⟨(R Z2177 u46 46),Z6779,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z2963,(R (R Z7829 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R u87 Z343 87),(R Z4586 u96 96),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1310,Z5648,Z1310,Z1310⟩,⟨(R u109 Z2324 109),Z7083,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z612 u92 92),Z4965,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u29 Z1588 29),Z5853,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2558 113),(R Z7345 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3566⟩,⟨⟨Z989,Z5241,Z989,Z989⟩,⟨Z1947,Z6394,Z1947,Z1947⟩,⟨Z2778,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2778,Z2778⟩,Z3774⟩⟩,⟨⟨⟨Z176,Z4240,Z176,Z176⟩,⟨(R u87 Z1178 87),Z5475,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u43 Z2221 43),(R (R Z6868 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2991⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4656,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1342,(R Z5768 u96 96),Z1342,Z1342⟩,⟨Z2435,Z7191,Z2435,Z2435⟩,Z3327⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5020 u96 96),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1731,Z5998,Z1731,Z1731⟩,⟨Z2647,(R Z7379 u16 16),Z2647,Z2647⟩,Z3619⟩,⟨⟨Z1005,Z5284,Z1005,Z1005⟩,⟨Z2041,(R (R Z6534 u30 30) u92 92),Z2041,Z2041⟩,⟨(R u87 Z2817 87),(R Z7644 u92 92),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1041 u92 92),(R Z5319 u102 102),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2063,(R (R Z6626 u64 64) u128 128),Z2063,Z2063⟩,⟨Z2853,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z231 65),Z4346,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1198 87),Z5505,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2242,Z6942,Z2242,Z2242⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z507 u78 78),Z4719,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1416 27),(R Z5795 u102 102),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u113 Z2511 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3455⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5049,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,(R Z6194 u92 92),Z1833,Z1833⟩,⟨(R u49 Z2694 49),(R Z7425 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1111,(R Z5381 u96 96),Z1111,Z1111⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6721 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2885,(R Z7770 u30 30),Z2885,Z2885⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4558 u96 96) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1253 u72 72) u96 96),(R Z5627 u102 102),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z7015 u64 64) u128 128),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3189⟩,⟨⟨Z565,Z4948,Z565,Z565⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(R Z5827 u102 102),(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,⟨(R u49 Z2530 49),(R Z7324 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3506⟩,⟨⟨Z927,(R Z5212 u96 96),Z927,Z927⟩,⟨Z1886,Z6338,Z1886,Z1886⟩,⟨Z2749,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2749,Z2749⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4213 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1137,(R Z5435 u102 102),Z1137,Z1137⟩,⟨Z2202,(R (R Z6792 u64 64) u128 128),Z2202,Z2202⟩,⟨(R u124 Z2973 124),(R (R Z7839 u64 64) u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u8 Z356 8),Z4620,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1317,(R Z5754 u96 96),Z1317,Z1317⟩,⟨(R u109 Z2328 109),(R (R Z7117 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3248⟩,⟨⟨(R Z616 u92 92),Z4985,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1630,Z5859,Z1630,Z1630⟩,⟨(R u49 Z2588 49),(R (R Z7354 u16 16) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3575⟩,⟨⟨Z993,Z5246,Z993,Z993⟩,⟨Z1956,(R Z6458 u30 30),Z1956,Z1956⟩,⟨(R Z2784 u102 102),Z7540,(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3795⟩⟩,⟨⟨⟨Z187,Z4252,Z187,Z187⟩,⟨(R u87 Z1182 87),Z5480,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u43 Z2225 43),(R (R Z6900 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R u65 Z440 65),Z4674,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1352,(R Z5773 u96 96),Z1352,Z1352⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7201 u64 64) u128 128),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3385⟩,⟨⟨Z753,Z5027,Z753,Z753⟩,⟨Z1756,Z6022,Z1756,Z1756⟩,⟨Z2661,(R Z7389 u16 16),Z2661,Z2661⟩,Z3637⟩,⟨⟨Z1010,(R Z5291 u102 102),Z1010,Z1010⟩,⟨Z2047,(R Z6558 u92 92),Z2047,Z2047⟩,⟨(R u87 Z2822 87),(R Z7654 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3845⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27793 ok27793)
