import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s32032 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 57349) (lf 57349)) (node (lf 12819193999) (lf 7822347315643144585246) (lf 12819193999) (lf 12819193999)) (node (lf 114912858317001) (lf 1044951123436044330) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718443) (lf 140753058463792) (lf 17114718443) (lf 17114718443))) (node (node (lf 109960357789828) (lf 11544060024) (lf 109960357789828) (lf 109960357789828)) (node (lf 105565532897448) (lf 864791195556511798) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120901705) (lf 747672308155727880) (lf 8120901705) (lf 8120901705)) (node (lf 8523817079) (lf 9003074071839315427408) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295408773) (lf 131954482544752) (lf 14295408773) (lf 14295408773)) (node (lf 97926681115943859833552900) (lf 8265096208204882935862) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 1153029266142167052) (lf 1925349) (lf 1925349)) (lf 3318163)) (node (node (lf 12282306727) (lf 112158239719448) (lf 12282306727) (lf 12282306727)) (node (lf 59928551710789) (lf 1008918474770874444) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789404873) (lf 846777896021753892) (lf 132506789404873) (lf 132506789404873)) (lf 3293509))) (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 1369155863667154984) (lf 900814494748966952) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1745107) (lf 140752455090226) (lf 1745107) (lf 1745107)) (node (lf 62129722499121) (lf 936852088934760508) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624270987) (lf 927848738507571264) (lf 13624270987) (lf 13624270987)) (node (lf 532541) (lf 918844286689706056) (lf 532541) (lf 532541)) (node (lf 1827037) (lf 7674647250169005228040) (lf 1827037) (lf 1827037)) (lf 2056315)) (node (node (lf 10330573011789929414664) (lf 1144001175226662936) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13490512007) (lf 9371846814931498893376) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 7674701296663068655630) (lf 7315726437) (lf 7315726437)) (lf 3424537)) (node (node (lf 57727649128487) (lf 139646433427480) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323589) (lf 9372026976508780085344) (lf 130306155323589) (lf 130306155323589)) (node (lf 8255299691) (lf 1153051257985663012) (lf 8255299691) (lf 8255299691)) (lf 3375445))) (node (node (node (lf 11074084997) (lf 123158389325848) (lf 11074084997) (lf 11074084997)) (node (lf 7852236837) (lf 7379562412976084877352) (lf 7852236837) (lf 7852236837)) (node (lf 9003002017000365523092) (lf 140752455336016) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011731837160) (lf 1099008063799459948) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706443) (lf 1144024264971190307) (lf 13892706443) (lf 13892706443)) (node (lf 140200686117047) (lf 113261241368654) (lf 140200686117047) (lf 140200686117047)) (node (lf 761933) (lf 7674701293364533772296) (lf 761933) (lf 761933)) (lf 69827243663423)) (node (node (lf 10551960982613777399830) (lf 123156845821976) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128106595147973) (lf 8855446067257749012544) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 828760197903564820) (lf 16443547845) (lf 16443547845)) (lf 3162407)) (node (node (lf 828755251310133384) (lf 1008900885134966814) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100948774286038799349235726) (lf 140751649472524) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315693645) (lf 8707709972986590625834) (lf 7315693645) (lf 7315693645)) (lf 3490145))) (node (node (node (lf 11208302727) (lf 107212987891742) (lf 11208302727) (lf 11208302727)) (node (lf 105015777091735) (lf 8265060171711282511912) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728663) (lf 828740405888663560) (lf 1728663) (lf 1728663)) (node (lf 66528306159701) (lf 1153049060572987452) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1225023080049508360) (lf 1080977167783411779) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 175926223028272) (lf 8265006136212335362102) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 1153011673955860492) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881521099197104318)) (node (node (lf 1400995) (lf 954868679756480536) (lf 1400995) (lf 1400995)) (node (lf 7969930299079227113608) (lf 954873080219074632) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 1153055654958497812) (lf 16040911015) (lf 16040911015)) (lf 3506485)) (node (node (lf 1925291) (lf 7822284265248361283614) (lf 1925291) (lf 1925291)) (node (lf 53331750412365) (lf 950362886474530852) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574799) (lf 936852081955274800) (lf 69826572574799) (lf 69826572574799)) (lf 3309933)))) (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 16040583335) (lf 8265096195010743402526) (lf 16040583335) (lf 16040583335)) (node (lf 132505178595529) (lf 140751649718314) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040911055) (lf 140753863868464) (lf 16040911055) (lf 16040911055))) (node (node (lf 109962438189188) (lf 139649520787582) (lf 109962438189188) (lf 109962438189188)) (node (lf 12886417576) (lf 1008906383632629814) (lf 12886417576) (lf 12886417576)) (node (lf 14564368585) (lf 8560036922513145774088) (lf 14564368585) (lf 14564368585)) (node (lf 8523800679) (lf 8781713156148537688168) (lf 8523800679) (lf 8523800679))) (node (node (lf 3691192343) (lf 139651063988344) (lf 3691192343) (lf 3691192343)) (node (lf 117111478853765) (lf 8855446061760190873654) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 1153051256375050252) (lf 1925351) (lf 1925351)) (lf 3244301)) (node (node (lf 127005875314855) (lf 1080977167783411736) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928820162573) (lf 9371900865823608832078) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388457) (lf 140749837729828) (lf 132506789388457) (lf 132506789388457)) (lf 3424585))) (node (node (node (lf 7158066364012550996100) (lf 11543011352) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282388627) (lf 1008900885806055464) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 17181597880) (lf 1744981) (lf 1744981)) (node (lf 13577312605488242360368) (lf 936853188446388286) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5167489035) (lf 1080971125838446656) (lf 5167489035) (lf 5167489035)) (node (lf 12953559213) (lf 1080973873275338824) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 882806691161735176) (lf 1827019) (lf 1827019)) (lf 17114816755)) (node (node (lf 2080595979) (lf 900812289282998296) (lf 2080595979) (lf 2080595979)) (node (lf 1646665) (lf 8855355995265201438784) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 1153035863346249742) (lf 7852630117) (lf 7852630117)) (lf 3244315)) (node (node (lf 57727112224777) (lf 7379454321087469649950) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323533) (lf 1004392885984198664) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846266603) (lf 846767993437683750) (lf 16846266603) (lf 16846266603)) (lf 3490133))) (node (node (node (lf 13221601413) (lf 139651063988248) (lf 13221601413) (lf 13221601413)) (node (lf 1387172460260261908) (lf 8265006128515753967656) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 778263) (lf 140753059438696) (lf 778263) (lf 778263)) (node (lf 1153054011597586640) (lf 7674701321951836094524) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 13892837519) (lf 1008918479804039244) (lf 13892837519) (lf 13892837519)) (node (lf 17114325175) (lf 116559776251988) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 8707800026287440527368) (lf 14832804045) (lf 14832804045)) (lf 14093884496544365527102)) (node (node (lf 12819095703) (lf 864791188308672536) (lf 12819095703) (lf 12819095703)) (node (lf 128106595147913) (lf 9372026958916594040896) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986815079) (lf 1153019371074240532) (lf 7986815079) (lf 7986815079)) (lf 3162411)) (node (node (lf 1044936279962452104) (lf 7084369466302363254814) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 131405666967755) (lf 950362884998135822) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307900154029) (lf 1153055656434892842) (lf 130307900154029) (lf 130307900154029)) (lf 3195235))) (node (node (node (lf 13355835527) (lf 107213658980392) (lf 13355835527) (lf 13355835527)) (node (lf 105015642841255) (lf 927833890268758056) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023623) (lf 828743704423596040) (lf 2023623) (lf 2023623)) (node (lf 991349) (lf 1153052359107919932) (lf 991349) (lf 991349))) (node (node (lf 3422724115) (lf 1080980466318344227) (lf 3422724115) (lf 3422724115)) (node (lf 12953559225) (lf 7527172402059630149686) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457315920) (lf 140746883989516) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304358904001)) (node (node (lf 95119098552453) (lf 1144019866924613656) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560262142083443753096) (lf 1080973869785677896) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 8560036937906308562980) (lf 1908841) (lf 1908841)) (lf 3244351)) (node (node (lf 130303739125901) (lf 9371810767442782191646) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434569) (lf 950352991003951142) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503584177088541573198) (lf 1098981670956531760) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 1138821) (lf 1138821)) (node (lf 130854635782310) (lf 8855446048566051340318) (lf 130854635782310) (lf 130854635782310)) (node (lf 132506252353741) (lf 116012436029488) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 1098979476094484530) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2885787659) (lf 900819985864613942) (lf 2885787659) (lf 2885787659)) (node (lf 16845889707) (lf 900825490133680192) (lf 16845889707) (lf 16845889707)) (node (lf 1007709) (lf 101164196954120) (lf 1007709) (lf 1007709)) (node (lf 17114783975) (lf 1153052362329145452) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671546503) (lf 864777994168942616) (lf 10671546503) (lf 10671546503)) (node (lf 8412634141899923931268) (lf 9372026953419035902006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 1153011674090078222) (lf 1990891) (lf 1990891)) (lf 3375377)) (node (node (lf 15503515783) (lf 1080980466318344216) (lf 15503515783) (lf 15503515783)) (node (lf 100344827939109294114947084) (lf 1144027563506466894) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110461608) (lf 8781496945983028166692) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3391821))) (node (node (node (lf 4630585349) (lf 100060054863896) (lf 4630585349) (lf 4630585349)) (node (lf 1089971177395601554) (lf 7084369471799921393704) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632852) (lf 1062972120223285308) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 1062963873617641552) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11610988677) (lf 1144021520621748288) (lf 11610988677) (lf 11610988677)) (node (lf 69823350956063) (lf 954875282731991116) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056395) (lf 1071957875511640072) (lf 2056395) (lf 2056395)) (lf 2056427)) (node (node (lf 1810581) (lf 92367030124568) (lf 1810581) (lf 1810581)) (node (lf 57729259970569) (lf 8265069192104676802624) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 6567779561946705330196) (lf 6778560549) (lf 6778560549)) (lf 3490079)) (node (node (lf 128104447402149) (lf 756691606870229022) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132676) (lf 122604673695752) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943819) (lf 7674692302657953431590) (lf 16040943819) (lf 16040943819)) (lf 3424599))) (node (node (node (lf 7231862348606289805445) (lf 878307491057238046) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11437512784544503578646) (lf 7527172394363048755240) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038938879508502) (lf 140753462091886) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846332147) (lf 8707746011679214305340) (lf 16846332147) (lf 16846332147))) (node (node (lf 5435940877) (lf 112158239719459) (lf 5435940877) (lf 5435940877)) (node (lf 12819292319) (lf 1144037462198173792) (lf 12819292319) (lf 12819292319)) (node (lf 778319) (lf 1153049057083326472) (lf 778319) (lf 778319)) (lf 141304358985967)) (node (node (lf 1843359) (lf 954863182198259736) (lf 1843359) (lf 1843359)) (node (lf 128107668906181) (lf 918844283200045128) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798631) (lf 140749837598740) (lf 7986798631) (lf 7986798631)) (lf 3326251)) (node (node (lf 1342130965958639626) (lf 7822239229252087496734) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 131405532684431) (lf 950352989795991572) (lf 131405532684431) (lf 131405532684431)) (node (lf 130307497500845) (lf 114361557975088) (lf 130307497500845) (lf 130307497500845)) (lf 3178857))) (node (node (node (lf 1122313) (lf 112161729380387) (lf 1122313) (lf 1122313)) (node (lf 7010591510958326464662) (lf 954855488033030184) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 738665108900970504) (lf 1777753) (lf 1777753)) (node (lf 134706416615636) (lf 1153035866970128452) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12013723795) (lf 116556286296131) (lf 12013723795) (lf 12013723795)) (node (lf 565315) (lf 900819989085880374) (lf 565315) (lf 565315)) (node (lf 17248821457) (lf 1098979473544347660) (lf 17248821457) (lf 17248821457)) (lf 141304291655872)) (node (node (lf 1026915284316102818) (lf 1008916274136809496) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7181295691) (lf 8265069198701746569292) (lf 7181295691) (lf 7181295691)) (node (lf 62129453998121) (lf 846766893926055972) (lf 62129453998121) (lf 62129453998121)) (lf 3440961)) (node (node (lf 846771849111306380) (lf 8855337962174994251806) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395977) (lf 1062965521677123622) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194347) (lf 1044942872669356080) (lf 16175194347) (lf 16175194347)) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 4362477609) (lf 9372026940224896368670) (lf 4362477609) (lf 4362477609)) (node (lf 1080987069898670284) (lf 130856044576816) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856913457) (lf 8707800049377184710706) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9597722763) (lf 107214598504502) (lf 9597722763) (lf 9597722763)) (node (lf 137451705696426) (lf 1008911881190768704) (lf 137451705696426) (lf 137451705696426)) (node (lf 1007691) (lf 1044909887320358920) (lf 1007691) (lf 1007691)) (lf 1693419988264583272)) (node (node (lf 13745439023113) (lf 954849988058529816) (lf 13745439023113) (lf 13745439023113)) (node (lf 5302198343) (lf 7822320312737077985344) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 1098979473678565390) (lf 1990819) (lf 1990819)) (lf 3522833)) (node (node (lf 26940786663461) (lf 123153356161048) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082829) (lf 1080980466855444564) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080992018976014504) (lf 1153029267752779812) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3408207))) (node (node (node (lf 4630683653) (lf 113262784528408) (lf 4630683653) (lf 4630683653)) (node (lf 3422855189) (lf 8264961092519480180776) (lf 3422855189) (lf 3422855189)) (node (lf 134704470204565) (lf 140751649865788) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347177) (lf 1062977067757174888) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1171471) (lf 109959216431139) (lf 1171471) (lf 1171471)) (node (lf 12953575607) (lf 1144026467081896012) (lf 12953575607) (lf 12953575607)) (node (lf 6510321741) (lf 8707709954294892953608) (lf 6510321741) (lf 6510321741)) (lf 1711434936395464764)) (node (node (lf 12684796045) (lf 109962706092056) (lf 12684796045) (lf 12684796045)) (node (lf 99135754527523827993837576) (lf 8265096213702441074752) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241445) (lf 9002749779680795328532) (lf 15638241445) (lf 15638241445)) (lf 3227941)) (node (node (lf 101716168319113) (lf 900814494077878302) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854107422429315212) (lf 1004417075240370184) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 1153024869840420902) (lf 1941613) (lf 1941613)) (lf 3375457))) (node (node (node (lf 2617368583) (lf 1008895937332641822) (lf 2617368583) (lf 2617368583)) (node (lf 101717107957927) (lf 900812292504485928) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023641) (lf 7010393326728413020168) (lf 2023641) (lf 2023641)) (node (lf 16846315699) (lf 9002947960054632546364) (lf 16846315699) (lf 16846315699))) (node (node (lf 3288440841) (lf 1144026468625399884) (lf 3288440841) (lf 3288440841)) (node (lf 1581121) (lf 7379562420672666271798) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 639588116121894924) (lf 1827023) (lf 1827023)) (lf 140204578889967)) (node (node (lf 319523) (lf 1144014369366392856) (lf 319523) (lf 319523)) (node (lf 119311039013001) (lf 8855365006862502707272) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257863) (lf 1153024868632461332) (lf 15638257863) (lf 15638257863)) (lf 3326257)) (node (node (lf 15772000427) (lf 9371765731446508404766) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092566125265038) (lf 950352990869733412) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1067481769849749676) (lf 134152767569968) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3342697))) (node (node (node (lf 40134926082057) (lf 116561320181844) (lf 40134926082057) (lf 40134926082057)) (node (lf 9076653869361651826838) (lf 9371954888128416448552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385241) (lf 7674584199774221926408) (lf 5973385241) (lf 5973385241)) (node (lf 134706416615636) (lf 8707908152260916215888) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1677893637) (lf 123156242038880) (lf 1677893637) (lf 1677893637)) (node (lf 1613893) (lf 8855355989767643299894) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 1153024868095590412) (lf 876647) (lf 876647)) (lf 3187075)) (node (node (lf 1368103) (lf 927853678659469336) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 8855392030659290234956) (lf 15772278987) (lf 15772278987)) (node (lf 108807456308923179341512744) (lf 6936777502612443775012) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3547567)) (node (node (lf 1062952877763625100) (lf 7822338308443889827870) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7583965261) (lf 116010826154026) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735759) (lf 1071971067906097200) (lf 140203907735759) (lf 140203907735759)) (lf 3375481))))) (node (node (node (node (node (lf 90117) (lf 3506553) (lf 90117) (lf 90117)) (node (lf 16040583339) (lf 8265069173412979130398) (lf 16040583339) (lf 16040583339)) (node (lf 123709085573325) (lf 1062965521945559082) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040943823) (lf 1071986461069115440) (lf 16040943823) (lf 16040943823))) (node (node (lf 900812293645844612) (lf 11543707715) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12886417590) (lf 918834391085056054) (lf 12886417590) (lf 12886417590)) (node (lf 5973286937) (lf 828753600028393480) (lf 5973286937) (lf 5973286937)) (node (lf 8121147495) (lf 1153051260938453072) (lf 8121147495) (lf 8121147495))) (node (node (lf 116558232961156) (lf 1144046257687216240) (lf 116558232961156) (lf 116558232961156)) (node (lf 117111747322053) (lf 8855392018564662329398) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 8560226075896518934540) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 11342766215) (lf 1144026463994478616) (lf 11342766215) (lf 11342766215)) (node (lf 42336231399437) (lf 9371954907919625748556) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404841) (lf 1044936279626416164) (lf 132506789404841) (lf 132506789404841)) (lf 3342661))) (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 918828893258481704) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 127558315606120) (lf 1728707) (lf 1728707)) (node (lf 62129454063665) (lf 1062952878501363772) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624500363) (lf 954870336271843392) (lf 13624500363) (lf 13624500363)) (node (lf 12953559213) (lf 927851485944463432) (lf 12953559213) (lf 12953559213)) (node (lf 1810643) (lf 9002812823478508863496) (lf 1810643) (lf 1810643)) (lf 1040507)) (node (node (lf 1261056275853262856) (lf 94569274605592) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 15503843527) (lf 7600977398250670227520) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 8560226076996030562318) (lf 7852597349) (lf 7852597349)) (lf 3473689)) (node (node (lf 57727112241161) (lf 774711505487986718) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724033677) (lf 1144037459111116896) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960491) (lf 1153052357497307172) (lf 7449960491) (lf 7449960491)) (lf 3391829))) (node (node (node (lf 13221568645) (lf 131952334995480) (lf 13221568645) (lf 13221568645)) (node (lf 7852236821) (lf 7527136365566029725736) (lf 7852236821) (lf 7852236821)) (node (lf 729159) (lf 1062977069569114216) (lf 729159) (lf 729159)) (node (lf 1085498367919587536) (lf 140753327554668) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671480967) (lf 1144024267454660680) (lf 10671480967) (lf 10671480967)) (node (lf 17114341567) (lf 1144027566593523790) (lf 17114341567) (lf 17114341567)) (node (lf 15101305045) (lf 7674728314962298044424) (lf 15101305045) (lf 15101305045)) (lf 69826975227967)) (node (node (lf 10551960982613777399822) (lf 131952938975256) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 110514274869385) (lf 1008911877701107776) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 6936777493816350752788) (lf 16443547813) (lf 16443547813)) (lf 3211559)) (node (node (lf 1044936279962468516) (lf 1080958479173025822) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100949364644900102929465358) (lf 140752454778892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429734148749317144652) (lf 1153024870108856362) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 1144003926154002462) (lf 13355786375) (lf 13355786375)) (node (lf 135802505339063) (lf 8855355982071061905448) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827015) (lf 7010402333927667777544) (lf 1827015) (lf 1827015)) (node (lf 958579) (lf 8781713131959281877052) (lf 958579) (lf 958579))) (node (node (lf 1225023082331226124) (lf 113262784872526) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 175926223011888) (lf 8855301946572114755638) (lf 175926223011888) (lf 175926223011888)) (node (lf 12986944728738600517712) (lf 1153012773467504652) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881518900173848766)) (node (node (lf 1466531) (lf 1008911876090232856) (lf 1466531) (lf 1466531)) (node (lf 8560226109437932765320) (lf 9371900862525073948744) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 747687701318516772) (lf 16577781927) (lf 16577781927)) (lf 3359031)) (node (node (lf 103915460059301) (lf 8265006123018195828766) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843434573) (lf 1044951123033391140) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438291535) (lf 1044938474622779440) (lf 69826438291535) (lf 69826438291535)) (lf 3342701)))) (node (node (node (node (lf 548875) (lf 3375485) (lf 548875) (lf 548875)) (node (lf 16040386703) (lf 8855392005370522796062) (lf 16040386703) (lf 16040386703)) (node (lf 132506252353743) (lf 14161477680) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718415) (lf 846777896961278002) (lf 17114718415) (lf 17114718415))) (node (node (lf 1138699) (lf 139649520484419) (lf 1138699) (lf 1138699)) (node (lf 12819341483) (lf 1080963977670688822) (lf 12819341483) (lf 12819341483)) (node (lf 15101272265) (lf 1153012773199069192) (lf 15101272265) (lf 15101272265)) (node (lf 8523800631) (lf 1153051262549065832) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691241495) (lf 756691601501437976) (lf 3691241495) (lf 3691241495)) (node (lf 125908377247941) (lf 1008906380142968886) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 1153052355886694412) (lf 1990887) (lf 1990887)) (lf 3293453)) (node (node (lf 127004935774343) (lf 113257751363608) (lf 127004935774343) (lf 127004935774343)) (node (lf 59928551661581) (lf 8855446074954330406990) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108474212521) (lf 7010609514903689986084) (lf 128108474212521) (lf 128108474212521)) (lf 3457353))) (node (node (node (lf 1089541) (lf 11543273496) (lf 1089541) (lf 1089541)) (node (lf 16308953267) (lf 1080958479844114472) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 950373883201585212) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312604388730732592) (lf 140750240546878) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1207006482449645572) (lf 105564055994432) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1564735) (lf 109962706485320) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 936849886690279432) (lf 2056415) (lf 2056415)) (lf 17114816747)) (node (node (lf 1270031589404983306) (lf 918826688060915736) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 57729259987013) (lf 918839885153534016) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 1153049057485979662) (lf 7315693637) (lf 7315693637)) (lf 3359007)) (node (node (lf 57727649128457) (lf 7527028273677414498334) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306960629957) (lf 1004393985495842824) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 1044926379994775590) (lf 15906726091) (lf 15906726091)) (lf 3539285))) (node (node (node (lf 11074183301) (lf 94568940027934) (lf 11074183301) (lf 11074183301)) (node (lf 1499191) (lf 8855301938875533361192) (lf 1499191) (lf 1499191)) (node (lf 974919) (lf 1099008065611399276) (lf 974919) (lf 974919)) (node (lf 1990771) (lf 9002866895261339729980) (lf 1990771) (lf 1990771))) (node (node (lf 927828394254614662) (lf 1080976068271767587) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1564831) (lf 1144030865128407124) (lf 1564831) (lf 1564831)) (node (lf 1810645) (lf 8781587002582412951560) (lf 1810645) (lf 1810645)) (lf 14093884494345342271550)) (node (node (lf 12819095695) (lf 900819985864507416) (lf 12819095695) (lf 12819095695)) (node (lf 119311039013061) (lf 1144019866925072448) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274535) (lf 846777894948012052) (lf 7047274535) (lf 7047274535)) (lf 3195179)) (node (node (lf 163830118498314) (lf 7379517371482252951582) (lf 163830118498314) (lf 163830118498314)) (node (lf 131405666967695) (lf 950373880114577422) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823949) (lf 101167015542832) (lf 132507057823949) (lf 132507057823949)) (lf 3228003))) (node (node (node (lf 11208417415) (lf 1144006675268616232) (lf 11208417415) (lf 11208417415)) (node (lf 135802505322675) (lf 9371873823335123632168) (lf 135802505322675) (lf 135802505322675)) (node (lf 1630359) (lf 6936642379230459625480) (lf 1630359) (lf 1630359)) (node (lf 8121131093) (lf 1153055657642852412) (lf 8121131093) (lf 8121131093))) (node (node (lf 1812127763) (lf 1080980466318344259) (lf 1812127763) (lf 1812127763)) (node (lf 17248559293) (lf 7600959378354602573878) (lf 17248559293) (lf 17248559293)) (node (lf 15101305041) (lf 828760197366693900) (lf 15101305041) (lf 15101305041)) (lf 141303419248833)) (node (node (lf 125905692598437) (lf 918844280247222296) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663051) (lf 9372026963314640552008) (lf 1663051) (lf 1663051)) (node (lf 62129454227529) (lf 1153012775078117412) (lf 62129454227529) (lf 62129454227529)) (lf 3350935)) (node (node (lf 103915460010125) (lf 7600959365160463040542) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 122606686961702) (lf 5436465225) (lf 5436465225)) (node (lf 13503584177088541540430) (lf 140750105313328) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 130853293572238) (lf 1008893186003435550) (lf 130853293572238) (lf 130853293572238)) (node (lf 132506252353737) (lf 127557509644336) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 7010609522600271380530) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5033271307) (lf 900827140072210486) (lf 5033271307) (lf 5033271307)) (node (lf 16845791403) (lf 918839888643194944) (lf 16845791403) (lf 16845791403)) (node (lf 761883) (lf 846751500763267080) (lf 761883) (lf 761883)) (node (lf 17114783927) (lf 1153055660864077932) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282224791) (lf 900806791724777496) (lf 12282224791) (lf 12282224791)) (node (lf 8412670170696942895236) (lf 1144014369366933558) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 936826793187737614) (lf 1925315) (lf 1925315)) (lf 3408145)) (node (node (lf 127005875298439) (lf 116556286296088) (lf 127005875298439) (lf 127005875298439)) (node (lf 100344827939107644646129676) (lf 8855446078252865290324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8855486620552901755048) (lf 9002857874867945439268) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457357))) (node (node (node (lf 2483134469) (lf 105564055535640) (lf 2483134469) (lf 2483134469)) (node (lf 4094058533) (lf 7379517376979811090472) (lf 4094058533) (lf 4094058533)) (node (lf 134704738771141) (lf 1071972722408276028) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363561) (lf 1071971072872398928) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13758472325) (lf 1008916278633300040) (lf 13758472325) (lf 13758472325)) (node (lf 69823216672799) (lf 1008918478260535372) (lf 69823216672799) (lf 69823216672799)) (node (lf 1126021967398977738) (lf 1098979473275912200) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 7852630077)) (node (node (lf 1548429) (lf 1144006672784883736) (lf 1548429) (lf 1548429)) (node (lf 57729796874249) (lf 8855365002464456196160) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 828752501322055700) (lf 15906709733) (lf 15906709733)) (lf 3522847)) (node (node (lf 101716168335497) (lf 9371702681051725103134) (lf 101716168335497) (lf 101716168335497)) (node (lf 8117504253868195217548) (lf 116010825875464) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943787) (lf 8560136018197622521894) (lf 16040943787) (lf 16040943787)) (lf 3490135))) (node (node (node (lf 1105927) (lf 918841536971112478) (lf 1105927) (lf 1105927)) (node (lf 11437512780695877238806) (lf 7822320299542938452008) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777875) (lf 5239505895649074839560) (lf 1777875) (lf 1777875)) (node (lf 16443662515) (lf 1153029269363392572) (lf 16443662515) (lf 16443662515))) (node (node (lf 3288457225) (lf 112158239719491) (lf 3288457225) (lf 3288457225)) (node (lf 17114325175) (lf 131952939040880) (lf 17114325175) (lf 17114325175)) (node (lf 1040479) (lf 1153051256106614792) (lf 1040479) (lf 1040479)) (lf 141304358985919)) (node (node (lf 1843393) (lf 1008906378532012056) (lf 1843393) (lf 1843393)) (node (lf 119310502109321) (lf 9371864833728054919240) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 7010609506107596963860) (lf 6912794663) (lf 6912794663)) (lf 3178801)) (node (node (lf 1342130965958639626) (lf 8264961087021922041886) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8781650092566125297862) (lf 116008409235476) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218402152652) (lf 127555697705008) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3211625))) (node (node (node (lf 2751668233) (lf 112161730093132) (lf 2751668233) (lf 2751668233)) (node (lf 9076653869361651925158) (lf 9371900844932887904296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 6567779555349635563528) (lf 6510288981) (lf 6510288981)) (node (lf 16443654372) (lf 9003056050843736145988) (lf 16443654372) (lf 16443654372))) (node (node (lf 945853788350218387) (lf 116561319755860) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1614019) (lf 9371846809433940754486) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005191888) (lf 140749837533196) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 1157564758318907584)) (node (node (lf 8412490009117514285188) (lf 1080973869248479256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893214411) (lf 8855365009061525962828) (lf 13893214411) (lf 13893214411)) (node (lf 66527500509225) (lf 1044925280483147812) (lf 66527500509225) (lf 66527500509225)) (lf 3473729)) (node (node (lf 1062952877763674276) (lf 900806794946347038) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436448841) (lf 1098994318696153126) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735783) (lf 140750642249776) (lf 140203907735783) (lf 140203907735783)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 62126769446953) (lf 1144001175227400222) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898670280) (lf 134154579509296) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856716849) (lf 1153035865762168882) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11476770955) (lf 1144021519950659638) (lf 11476770955) (lf 11476770955)) (node (lf 137451571396778) (lf 1080969475228827712) (lf 137451571396778) (lf 137451571396778)) (node (lf 614427) (lf 140746615554056) (lf 614427) (lf 614427)) (lf 1693419988264583256)) (node (node (lf 1261021641035644936) (lf 1008893184392282136) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 6912811079) (lf 8265042170506912530496) (lf 6912811079) (lf 6912811079)) (node (lf 1597603) (lf 140749837549582) (lf 1597603) (lf 1597603)) (lf 3277077)) (node (node (lf 22542605918217) (lf 1144037459110920216) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 9372026969911710318676) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925227) (lf 8707800041680603316260) (lf 1925227) (lf 1925227)) (lf 3440975))) (node (node (node (lf 4630814725) (lf 123151745048600) (lf 4630814725) (lf 4630814725)) (node (lf 7852154917) (lf 8855256902879259574312) (lf 7852154917) (lf 7852154917)) (node (lf 9003002018649834406084) (lf 140750105600060) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856721) (lf 1099005864776204392) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5301854223) (lf 109962102505544) (lf 5301854223) (lf 5301854223)) (node (lf 1581247) (lf 954876382243618894) (lf 1581247) (lf 1581247)) (node (lf 794717) (lf 8781496930589865377800) (lf 794717) (lf 794717)) (lf 1711434935858593852)) (node (node (lf 120958896734348) (lf 112161729380376) (lf 120958896734348) (lf 120958896734348)) (node (lf 99135754527527676485877768) (lf 8855392024062220468288) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443613413) (lf 1153011674492731412) (lf 16443613413) (lf 16443613413)) (lf 3260709)) (node (node (lf 128105521160357) (lf 918828892587393054) (lf 128105521160357) (lf 128105521160357)) (node (lf 8707854109071898083468) (lf 1044951121154342920) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742797) (lf 7674701309857208188966) (lf 7315742797) (lf 7315742797)) (lf 3408225))) (node (node (node (lf 4765048839) (lf 1008913529518686238) (lf 4765048839) (lf 4765048839)) (node (lf 101717107957911) (lf 9371846801737359360040) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777815) (lf 7674476113383164837896) (lf 1777815) (lf 1777815)) (node (lf 9224480056519836713138) (lf 1153035866433257532) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5435924489) (lf 954876383787122766) (lf 5435924489) (lf 5435924489)) (node (lf 35738356260913) (lf 7527136373262611120182) (lf 35738356260913) (lf 35738356260913)) (node (lf 2089183) (lf 7010402336126691033100) (lf 2089183) (lf 2089183)) (lf 140204578824383)) (node (node (lf 352291) (lf 900825483422728216) (lf 352291) (lf 352291)) (node (lf 128107132035209) (lf 927851482454802504) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257831) (lf 8707800032884510294036) (lf 15638257831) (lf 15638257831)) (lf 3195187)) (node (node (lf 11611234443) (lf 7379562407478526738462) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092016033906830) (lf 116009482977316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994217999302828) (lf 17181376560) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3178861))) (node (node (node (lf 110512261111943) (lf 123156846370912) (lf 110512261111943) (lf 110512261111943)) (node (lf 9076653868811560468630) (lf 1080956277599633448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 8560027915313891016712) (lf 6510288969) (lf 6510288969)) (node (lf 16443539668) (lf 8781695128555888640080) (lf 16443539668) (lf 16443539668))) (node (node (lf 5704458261) (lf 123158389522528) (lf 5704458261) (lf 5704458261)) (node (lf 46734412161093) (lf 918834387595395126) (lf 46734412161093) (lf 46734412161093)) (node (lf 876611) (lf 7674701295563557027852) (lf 876611) (lf 876611)) (lf 3219847)) (node (node (lf 10846928731713944436742) (lf 954875276826345496) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13893197963) (lf 954875279242330188) (lf 13893197963) (lf 13893197963)) (node (lf 108807751456828358694338600) (lf 7010564478907416199204) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178821)) (node (node (lf 12819194023) (lf 8265060166213724373022) (lf 12819194023) (lf 12819194023)) (node (lf 6510223433) (lf 950363986388828202) (lf 6510223433) (lf 6510223433)) (node (lf 17114734831) (lf 140751447654448) (lf 17114734831) (lf 17114734831)) (lf 3408249))))) (node (node (node (node (node (lf 90119) (lf 3539321) (lf 90119) (lf 90119)) (node (lf 16040419471) (lf 927828392710619166) (lf 16040419471) (lf 16040419471)) (node (lf 132505178595533) (lf 1071972721200316458) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773452495) (lf 140753326932016) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 900812293645844612) (lf 13087637624) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12416630952) (lf 927841590339813430) (lf 12416630952) (lf 12416630952)) (node (lf 8120901657) (lf 6936723444023752441864) (lf 8120901657) (lf 8120901657)) (node (lf 8121147447) (lf 1153052360450097232) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 1144046259834699888) (lf 1237015) (lf 1237015)) (node (lf 112713432342661) (lf 954863184614424630) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 1153035863212032012) (lf 1876163) (lf 1876163)) (lf 3547567)) (node (node (lf 15503532199) (lf 954876376337989656) (lf 15503532199) (lf 15503532199)) (node (lf 59928820162629) (lf 9372026965513663807564) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108608430249) (lf 1062950678135930916) (lf 128108608430249) (lf 128108608430249)) (lf 3375433))) (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 7717969971) (lf 927836092513239080) (lf 7717969971) (lf 7717969971)) (node (lf 1990867) (lf 134152767570003) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992464) (lf 1098981675520393276) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 909820592747806859) (lf 1008911880586788928) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1581245) (lf 954873083708735560) (lf 1581245) (lf 1581245)) (node (lf 1810635) (lf 846777894142705672) (lf 1810635) (lf 1810635)) (lf 1007731)) (node (node (lf 1261056275853246472) (lf 819747494782369816) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 13893165191) (lf 7822338327135587500096) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 8707800029585975410702) (lf 7047258181) (lf 7047258181)) (lf 3490073)) (node (node (lf 26940786647049) (lf 6715371534432717832222) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306960662733) (lf 1144046255204139120) (lf 130306960662733) (lf 130306960662733)) (node (lf 7181262891) (lf 1153055656032239652) (lf 7181262891) (lf 7181262891)) (lf 3424597))) (node (node (node (lf 10000375941) (lf 13087211544) (lf 10000375941) (lf 10000375941)) (node (lf 7852040213) (lf 7600923341861002149928) (lf 7852040213) (lf 7852040213)) (node (lf 974937) (lf 1062977070374420584) (lf 974937) (lf 974937)) (node (lf 1153054011731837136) (lf 140753461772398) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 113810124955783) (lf 1144024264971190339) (lf 113810124955783) (lf 113810124955783)) (node (lf 1564855) (lf 1008922876307046484) (lf 1564855) (lf 1564855)) (node (lf 15101305037) (lf 1153029265873731592) (lf 15101305037) (lf 15101305037)) (lf 14093884496544902529118)) (node (node (lf 10551960982613777367054) (lf 11543707672) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107132035271) (lf 9371954901322555981888) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 7010564470111323176980) (lf 15369543845) (lf 15369543845)) (lf 3227943)) (node (node (lf 1044928033423917192) (lf 94568604172318) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929432590) (lf 950340894765252622) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873101) (lf 1153029268155433002) (lf 132507057873101) (lf 132507057873101)) (lf 3539297))) (node (node (node (lf 10134610055) (lf 1144021518340046878) (lf 10134610055) (lf 10134610055)) (node (lf 101717107859607) (lf 918826691014000680) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023647) (lf 7674485120582419595272) (lf 2023647) (lf 2023647)) (node (lf 8121131109) (lf 9003074060844199149628) (lf 8121131109) (lf 8121131109))) (node (node (lf 1225023082331226120) (lf 1144027568137027662) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 12953575609) (lf 864791192066850870) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348696) (lf 846753699786522636) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9408965512754617893054)) (node (node (lf 1351717) (lf 1080969471201902616) (lf 1351717) (lf 1351717)) (node (lf 8560262138234951729288) (lf 1008916275747618888) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 828753601907441700) (lf 15503777959) (lf 15503777959)) (lf 3424567)) (node (node (lf 95119232770189) (lf 8855301933377975222302) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465229) (lf 1044957720103157796) (lf 5436465229) (lf 5436465229)) (node (lf 13503584177088541573222) (lf 1062952873400696880) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3162479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040583311) (lf 954849990474891294) (lf 16040583311) (lf 16040583311)) (node (lf 123709085556937) (lf 14966784048) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372026984762366017742) (lf 936849889508851762) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1006739467) (lf 139651064365182) (lf 1006739467) (lf 1006739467)) (node (lf 12685041835) (lf 100067101835318) (lf 12685041835) (lf 12685041835)) (node (lf 123159866671304) (lf 828755799051681800) (lf 123159866671304) (lf 123159866671304)) (node (lf 17114783987) (lf 1153052362060709992) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671546515) (lf 94568603435032) (lf 10671546515) (lf 10671546515)) (node (lf 8412670172896167502018) (lf 9371954895824997842998) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 1153055654421626892) (lf 1892547) (lf 1892547)) (lf 3326221)) (node (node (lf 12282290311) (lf 1144027563506122776) (lf 12282290311) (lf 12282290311)) (node (lf 100344827939109294114947140) (lf 1008919574282502222) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789159081) (lf 7674692301558441803812) (lf 132506789159081) (lf 132506789159081)) (lf 3539273))) (node (node (node (lf 1409359877) (lf 13087637528) (lf 1409359877) (lf 1409359877)) (node (lf 133602945163411) (lf 94569275260968) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762974726248130400632900) (lf 1044951124644003900) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 1062957276547874884) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11610988683) (lf 107215269593152) (lf 11610988683) (lf 11610988683)) (node (lf 35738356211743) (lf 1144024268058640456) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728715) (lf 1044936277747367944) (lf 1728715) (lf 1728715)) (lf 2089211)) (node (node (lf 1220749) (lf 954855485616750616) (lf 1220749) (lf 1220749)) (node (lf 57729796874309) (lf 9371864829330008408128) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 1153051256509267982) (lf 7315693605) (lf 7315693605)) (lf 3440927)) (node (node (lf 101716168335525) (lf 8264898036627138740254) (lf 101716168335525) (lf 101716168335525)) (node (lf 121509793800333) (lf 950352988990685192) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726059) (lf 140748628820006) (lf 15906726059) (lf 15906726059)) (lf 3359063))) (node (node (node (lf 13221666949) (lf 107213927727134) (lf 13221666949) (lf 13221666949)) (node (lf 34638307680295) (lf 864783495485456424) (lf 34638307680295) (lf 34638307680295)) (node (lf 581655) (lf 140753327775852) (lf 581655) (lf 581655)) (node (lf 7852679219) (lf 1153025970828460092) (lf 7852679219) (lf 7852679219))) (node (node (lf 1006739465) (lf 1080976068271767619) (lf 1006739465) (lf 1006739465)) (node (lf 2089151) (lf 1080987067414872160) (lf 2089151) (lf 2089151)) (node (lf 1810637) (lf 9002947931467330224136) (lf 1810637) (lf 1810637)) (lf 115457101795695841518534718)) (node (node (lf 999903581552427150) (lf 918834384642424856) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 128107132035269) (lf 7600977402648716738632) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986864231) (lf 1062950677062189076) (lf 7986864231) (lf 7986864231)) (lf 3244331)) (node (node (lf 163834346430498) (lf 7527091324072197799966) (lf 163834346430498) (lf 163834346430498)) (node (lf 113813078204559) (lf 1098994317085540366) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057823917) (lf 103366441533488) (lf 132507057823917) (lf 132507057823917)) (lf 3309923))) (node (node (node (lf 13356032135) (lf 105564660326464) (lf 13356032135) (lf 13356032135)) (node (lf 100617327796375) (lf 8265096200508301541416) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023575) (lf 7674512142180183867400) (lf 2023575) (lf 2023575)) (node (lf 958565) (lf 8781587032269226901566) (lf 958565) (lf 958565))) (node (node (lf 10134659219) (lf 1080980471888609364) (lf 10134659219) (lf 10134659219)) (node (lf 17248559289) (lf 8265042165009354391606) (lf 17248559289) (lf 17248559289)) (node (lf 15101272273) (lf 846777894411141132) (lf 15101272273) (lf 15101272273)) (lf 141304291786976)) (node (node (lf 125905424130181) (lf 927851479636181016) (lf 125905424130181) (lf 125905424130181)) (node (lf 5302231115) (lf 1144024264971583560) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642313) (lf 1153014974101405732) (lf 66528037642313) (lf 66528037642313)) (lf 3375425)) (node (node (lf 130304812884133) (lf 7822320294045380313118) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223439) (lf 950362886608748582) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735787) (lf 140750239547440) (lf 140203907735787) (lf 140203907735787)) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 130854635782286) (lf 9371954882630858309662) (lf 130854635782286) (lf 130854635782286)) (node (lf 1008921229322191048) (lf 127558314950704) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856946225) (lf 9002857882564526833714) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2885804043) (lf 954870335600754742) (lf 2885804043) (lf 2885804043)) (node (lf 104466222563498) (lf 927847087897952320) (lf 104466222563498) (lf 104466222563498)) (node (lf 680011) (lf 882780298319101960) (lf 680011) (lf 680011)) (node (lf 16577781943) (lf 1153055660998295662) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 918821190502694936) (lf 12282159239) (lf 12282159239)) (node (lf 8412670172895966150788) (lf 7527172407557188288576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 140747018207246) (lf 1925283) (lf 1925283)) (lf 3440913)) (node (node (lf 8486322021408760414342) (lf 1144030862041055256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724082885) (lf 1008922872817385556) (lf 114912724082885) (lf 114912724082885)) (node (lf 1049465172316979368) (lf 1153024869706203172) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490125))) (node (node (node (lf 4630618117) (lf 107215269134360) (lf 4630618117) (lf 4630618117)) (node (lf 4094058517) (lf 7527091329569755938856) (lf 4094058517) (lf 4094058517)) (node (lf 119311307415701) (lf 1098994320172548156) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192074449) (lf 1098992670636671056) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13758734477) (lf 1008916280780783688) (lf 13758734477) (lf 13758734477)) (node (lf 1432213955031851062) (lf 1080976072298594380) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 1810525) (lf 140749837500424) (lf 1810525) (lf 1810525)) (lf 1711434936395595868)) (node (node (lf 1810573) (lf 100067101294616) (lf 1810573) (lf 1810573)) (node (lf 99135754527527676485877828) (lf 927847084408291392) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 6936714443421567451156) (lf 16443580645) (lf 16443580645)) (lf 3178789)) (node (node (lf 128105521160359) (lf 819749700785061918) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707800064226900869260) (lf 122607895642120) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15772246187) (lf 8707709970787567370278) (lf 15772246187) (lf 15772246187)) (lf 3359067))) (node (node (node (lf 1006706695) (lf 927848736225869854) (lf 1006706695) (lf 1006706695)) (node (lf 11437512784544503480342) (lf 8265042157312772997160) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827033) (lf 630578717843881992) (lf 1827033) (lf 1827033)) (node (lf 16846348531) (lf 8560226102284798001212) (lf 16846348531) (lf 16846348531))) (node (node (lf 5435940873) (lf 112163273244748) (lf 5435940873) (lf 5435940873)) (node (lf 140200551833759) (lf 1144046258291196016) (lf 140200551833759) (lf 140200551833759)) (node (lf 778271) (lf 1153052355618258952) (lf 778271) (lf 778271)) (lf 141304358953151)) (node (node (lf 15033958558) (lf 1080963973643681816) (lf 15033958558) (lf 15033958558)) (node (lf 128106595131529) (lf 7822347338732888768584) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 8707709960891962720276) (lf 16040927463) (lf 16040927463)) (lf 3211569)) (node (node (lf 1417387) (lf 8855256897381701435422) (lf 1417387) (lf 1417387)) (node (lf 8191291231262545068174) (lf 1062965520469164052) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994218402152620) (lf 129754720993328) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3228009))) (node (node (node (lf 4899151881) (lf 112163273670732) (lf 4899151881) (lf 4899151881)) (node (lf 9076653869361651925142) (lf 8855446054063609479208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 828752500516749320) (lf 5973385289) (lf 5973385289)) (node (lf 16443654356) (lf 1153051260133146692) (lf 16443654356) (lf 16443654356))) (node (node (lf 1220629) (lf 1144030866671910996) (lf 1220629) (lf 1220629)) (node (lf 1630403) (lf 7822338321638029361206) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 7674692288364302270476) (lf 843877) (lf 843877)) (lf 1157564758318907584)) (node (node (lf 1026913085091496068) (lf 109959216431128) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15772262603) (lf 9371873843126332932172) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487820872) (lf 140748494602276) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3506497)) (node (node (lf 1062944631225090188) (lf 9371846796239801221150) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 116009885630506) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058063) (lf 1044949469739221040) (lf 132507192058063) (lf 132507192058063)) (lf 3539313)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 7583703081) (lf 819749701456150568) (lf 7583703081) (lf 7583703081)) (node (lf 1080987069898653896) (lf 17181597744) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695761) (lf 1153051258925187122) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624254603) (lf 900827140743299136) (lf 13624254603) (lf 13624254603)) (node (lf 137451705614506) (lf 105564659974208) (lf 137451705614506) (lf 137451705614506)) (node (lf 1007643) (lf 828760197098258440) (lf 1007643) (lf 1007643)) (lf 1693419988264484952)) (node (node (lf 10330573011789929414664) (lf 1080950779503951896) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13893181639) (lf 8855337980866691924032) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 8707709957593427836942) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375385)) (node (node (lf 57727112241189) (lf 131949449314328) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 1144030862041350228) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 1153035864822644772) (lf 7449976939) (lf 7449976939)) (lf 3457359))) (node (node (node (lf 9463472261) (lf 123156241842200) (lf 9463472261) (lf 9463472261)) (node (lf 7852154901) (lf 819747499211669544) (lf 7852154901) (lf 7852154901)) (node (lf 8117540287063797563540) (lf 140752455172156) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347153) (lf 140753059119208) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9961593097067773902854) (lf 109959216431171) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 17114341567) (lf 1008919577772163150) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 9002857859474782650376) (lf 6241820749) (lf 6241820749)) (lf 1711431637323710524)) (node (node (lf 1302559) (lf 113261241024536) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485861384) (lf 954868682172563520) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676933) (lf 1153014973027663892) (lf 15906676933) (lf 15906676933)) (lf 3309861)) (node (node (lf 128104447385737) (lf 927836091842150430) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695823) (lf 1044957718224109576) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 1153035864956862502) (lf 7584194661) (lf 7584194661)) (lf 3440993))) (node (node (node (lf 9597689991) (lf 1080971123556745246) (lf 9597689991) (lf 9597689991)) (node (lf 135802102669491) (lf 7600977385056530694184) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728711) (lf 1152998479547695112) (lf 1728711) (lf 1728711)) (node (lf 2007157) (lf 8707908141265799938108) (lf 2007157) (lf 2007157))) (node (node (lf 5436219405) (lf 1008919579315667022) (lf 5436219405) (lf 5436219405)) (node (lf 175926223028284) (lf 7600923349557583544374) (lf 175926223028284) (lf 175926223028284)) (node (lf 1826975) (lf 7674485122781442850828) (lf 1826975) (lf 1826975)) (lf 9445881521099734106334)) (node (node (lf 1351843) (lf 918839882200645656) (lf 1351843) (lf 1351843)) (node (lf 128107668906121) (lf 9371873840927309676616) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577847527) (lf 1153051256911921172) (lf 16577847527) (lf 16577847527)) (lf 3391797)) (node (node (lf 15772000427) (lf 7527136360068471586846) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 122606552743972) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 855787287454646320) (lf 1957999) (lf 1957999)) (lf 3195245))) (node (node (node (lf 110512261111941) (lf 123158389948512) (lf 110512261111941) (lf 110512261111941)) (node (lf 106115288719529) (lf 9372026945722454507560) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120967257) (lf 9002749773083725561864) (lf 8120967257) (lf 8120967257)) (node (lf 2023543) (lf 1153049061915164752) (lf 2023543) (lf 2023543))) (node (node (lf 10182981044251920580612) (lf 1144037461594194016) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 97926681079912863791333380) (lf 9371864823832450269238) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 1153025967607234572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3252619)) (node (node (lf 10847144912192706764834) (lf 1008918473160097816) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8634004080183119200394) (lf 9371900864724097204300) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751488355205487591464) (lf 9002812838871671652388) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3195205)) (node (node (lf 11476983951) (lf 918821193455861790) (lf 11476983951) (lf 11476983951)) (node (lf 7583965257) (lf 950367284923760682) (lf 7583965257) (lf 7583965257)) (node (lf 16175194319) (lf 1062977062656868400) (lf 16175194319) (lf 16175194319)) (lf 3424633))))) (node (node (node (node (node (lf 548871) (lf 3187075) (lf 548871) (lf 548871)) (node (lf 12819161231) (lf 9371873817837565493278) (lf 12819161231) (lf 12819161231)) (node (lf 123709085573321) (lf 1098994318964588586) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718439) (lf 140753461166128) (lf 17114718439) (lf 17114718439))) (node (node (lf 109962438189190) (lf 139649520484387) (lf 109962438189190) (lf 109962438189190)) (node (lf 105565532897448) (lf 954863188104085558) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101272277) (lf 7674593206973476683784) (lf 15101272277) (lf 15101272277)) (node (lf 8523800691) (lf 1153055658985029712) (lf 8523800691) (lf 8523800691))) (node (node (lf 2080579607) (lf 139648916504696) (lf 2080579607) (lf 2080579607)) (node (lf 125908377215173) (lf 9371900852629469298742) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 1153049057351761932) (lf 1876131) (lf 1876131)) (lf 3178765)) (node (node (lf 100616656707719) (lf 1008919572671741976) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535388872717) (lf 1144026463994839116) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 1098979475154960420) (lf 132506789388489) (lf 132506789388489)) (lf 3408201))) (node (node (node (lf 1597587) (lf 107212987154456) (lf 1597587) (lf 1597587)) (node (lf 11289920813158002606098) (lf 954857690277511208) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728659) (lf 134154580066420) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510795824) (lf 140750106329148) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1155085) (lf 1008913531800387648) (lf 1155085) (lf 1155085)) (node (lf 1548461) (lf 1008916279237279816) (lf 1548461) (lf 1548461)) (node (lf 2056413) (lf 855785093397463048) (lf 2056413) (lf 2056413)) (lf 1007723)) (node (node (lf 2080595987) (lf 864783491727163416) (lf 2080595987) (lf 2080595987)) (node (lf 8486430125394151096454) (lf 8265060184905422045248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258149) (lf 9002947934765865107470) (lf 7047258149) (lf 7047258149)) (lf 3522841)) (node (node (lf 57727649128485) (lf 7084306415907579953182) (lf 57727649128485) (lf 57727649128485)) (node (lf 121510062301325) (lf 950349690455752712) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960235) (lf 101166210220070) (lf 16040960235) (lf 16040960235)) (lf 3473749))) (node (node (node (lf 11074117765) (lf 139648916504600) (lf 11074117765) (lf 11074117765)) (node (lf 1387172460931465236) (lf 7822284270745919422504) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 729111) (lf 1099005866588143720) (lf 729111) (lf 729111)) (node (lf 1153054011731804368) (lf 140753864425588) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13892706439) (lf 1144024269602144328) (lf 13892706439) (lf 13892706439)) (node (lf 12819292319) (lf 1080980470345105492) (lf 12819292319) (lf 12819292319)) (node (lf 1843421) (lf 8560226073697495678984) (lf 1843421) (lf 1843421)) (lf 14093884496544902398014)) (node (node (lf 10671546511) (lf 139649520484376) (lf 10671546511) (lf 10671546511)) (node (lf 114912455614601) (lf 1080969471739166784) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 9002812830075578630164) (lf 7449944167) (lf 7449944167)) (lf 3326247)) (node (node (lf 1044936279962468488) (lf 1144008873956327454) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644899552838074382) (lf 950352989393338382) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057873069) (lf 1153049059365027882) (lf 132507057873069) (lf 132507057873069)) (lf 3162467))) (node (node (node (lf 11208351879) (lf 864783498371137576) (lf 11208351879) (lf 11208351879)) (node (lf 135802102669479) (lf 9371864816135868874792) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826967) (lf 1152999579059339272) (lf 1826967) (lf 1826967)) (node (lf 8121131093) (lf 1153051259596275772) (lf 8121131093) (lf 8121131093))) (node (node (lf 1204243) (lf 1008922877850550356) (lf 1204243) (lf 1204243)) (node (lf 17248559295) (lf 9371810780636921724982) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457348688) (lf 936825693676109836) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304358904033)) (node (node (lf 10773348921001831055364) (lf 105561169854488) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560262142083443769480) (lf 9371954905720602493000) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9076870068535266164902) (lf 6936723459416915230756) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506487)) (node (node (lf 130303739125925) (lf 864777997927317534) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412361) (lf 140752454975524) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503521126143666995278) (lf 1071960072789655600) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3244399)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 104465014505614) (lf 9371900839435329765406) (lf 104465014505614) (lf 104465014505614)) (node (lf 132505178579145) (lf 116011093688368) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 1062950679075455026) (lf 1974385) (lf 1974385))) (node (node (lf 1812045835) (lf 900819985864507427) (lf 1812045835) (lf 1812045835)) (node (lf 16845873323) (lf 1144014372453990454) (lf 16845873323) (lf 16845873323)) (node (lf 761931) (lf 7674611221371986198536) (lf 761931) (lf 761931)) (node (lf 16577880247) (lf 1153055660595642472) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 819741997224149016) (lf 12282159251) (lf 12282159251)) (node (lf 7822338331541218279556) (lf 1080963974181027894) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 1153002877996924942) (lf 1892515) (lf 1892515)) (lf 3293455)) (node (node (lf 15503646887) (lf 1008922871206674456) (lf 15503646887) (lf 15503646887)) (node (lf 100344237589254090412032012) (lf 9372026966613175435342) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992019110461640) (lf 8707709969688055742500) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375437))) (node (node (node (lf 2483101701) (lf 100059182293016) (lf 2483101701) (lf 2483101701)) (node (lf 16308920467) (lf 1144008874627416104) (lf 16308920467) (lf 16308920467)) (node (lf 102762089264516544363790356) (lf 1062965523153518652) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363565) (lf 1044949475108126800) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13758472331) (lf 1144019869408149568) (lf 13758472331) (lf 13758472331)) (node (lf 69823350956087) (lf 927853684967718988) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056403) (lf 1062950676256882696) (lf 2056403) (lf 2056403)) (lf 2056435)) (node (node (lf 1548437) (lf 1008898681950502936) (lf 1548437) (lf 1548437)) (node (lf 44535120437257) (lf 7822347334334842257472) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 1153055654555844622) (lf 7852564517) (lf 7852564517)) (lf 3473695)) (node (node (lf 92919941079177) (lf 8855193846986918133790) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886822541) (lf 116007603929096) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846282987) (lf 1044936279760633894) (lf 16846282987) (lf 16846282987)) (lf 3408215))) (node (node (node (lf 13221798021) (lf 864780749256523806) (lf 13221798021) (lf 13221798021)) (node (lf 34638307581975) (lf 9371810772940340330536) (lf 34638307581975) (lf 34638307581975)) (node (lf 974871) (lf 140753327874156) (lf 974871) (lf 974871)) (node (lf 16577896691) (lf 7674728343549600366652) (lf 16577896691) (lf 16577896691))) (node (node (lf 3288457229) (lf 1080976073842098252) (lf 3288457229) (lf 3288457229)) (node (lf 17114325151) (lf 123156846018656) (lf 17114325151) (lf 17114325151)) (node (lf 794719) (lf 1153035862943596552) (lf 794719) (lf 794719)) (lf 141304358985975)) (node (node (lf 1581215) (lf 927841584031383576) (lf 1581215) (lf 1581215)) (node (lf 114912455598217) (lf 8855355999663247949896) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 1098979474081218580) (lf 7449927719) (lf 7449927719)) (lf 3309867)) (node (node (lf 1342130965958639626) (lf 7600878300367170224158) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 131405532717199) (lf 140751649488910) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057627309) (lf 104465953177648) (lf 132507057627309) (lf 132507057627309)) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 107215270019136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015642742935) (lf 8855392010868080934952) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002143725928598) (lf 6125057697579801018376) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 958549) (lf 1153055657777070142) (lf 958549) (lf 958549))) (node (node (lf 12013707411) (lf 116556286296099) (lf 12013707411) (lf 12013707411)) (node (lf 1153027620231151800) (lf 8855337975369133785142) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821465) (lf 1062950676525318156) (lf 17248821465) (lf 17248821465)) (lf 141304291786944)) (node (node (lf 774711505958748292) (lf 954873077803057176) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5167996939) (lf 7822347340931912024140) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642281) (lf 101166076002340) (lf 66528037642281) (lf 66528037642281)) (lf 3408193)) (node (node (lf 130303739076749) (lf 8265042151815214858270) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583965263) (lf 1044957720237375526) (lf 7583965263) (lf 7583965263)) (node (lf 132507192090831) (lf 936856480001851440) (lf 132507192090831) (lf 132507192090831)) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 130854635749518) (lf 1080950780041494558) (lf 130854635749518) (lf 130854635749518)) (node (lf 1080978823360118984) (lf 129756532932656) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856913489) (lf 1153024870645727282) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2885902347) (lf 1008913531129298998) (lf 2885902347) (lf 2885902347)) (node (lf 137451705696434) (lf 954868685662224448) (lf 137451705696434) (lf 137451705696434)) (node (lf 679963) (lf 936823494652854280) (lf 679963) (lf 679963)) (lf 13872496543863466164312)) (node (node (lf 819742003734659206) (lf 927828389891653656) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1630279) (lf 7600959383852160712768) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 936849887092932622) (lf 1990851) (lf 1990851)) (lf 3457297)) (node (node (lf 1384489) (lf 1080987063388209176) (lf 1384489) (lf 1384489)) (node (lf 130306155323595) (lf 9371954912317672259668) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080992019110232232) (lf 7674701308757696561188) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3359055))) (node (node (node (lf 2483200005) (lf 112163272884248) (lf 2483200005) (lf 2483200005)) (node (lf 7852236851) (lf 7600878305864728363048) (lf 7852236851) (lf 7852236851)) (node (lf 134704738771093) (lf 140750105501756) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363537) (lf 140751448506448) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 918828891447050372) (lf 1080973874818842696) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1432213954964668446) (lf 112161729740876) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 6510321749) (lf 7674692286165279014920) (lf 6510321749) (lf 6510321749)) (lf 1711434936395595836)) (node (node (lf 1810621) (lf 105564659515416) (lf 1810621) (lf 1810621)) (node (lf 99135164195684672269221896) (lf 9371873836529263165504) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 7010501419716539875348) (lf 15638241477) (lf 15638241477)) (lf 3195173)) (node (node (lf 128104447402121) (lf 864785697058848798) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132620) (lf 950373879711924232) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023324234301610) (lf 8781496947082539794470) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3318163))) (node (node (node (lf 2617319431) (lf 954870333990141982) (lf 2617319431) (lf 2617319431)) (node (lf 105015777091763) (lf 8855337967672552390696) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777863) (lf 828739306377019400) (lf 1777863) (lf 1777863)) (node (lf 16577880243) (lf 8707800054874742849596) (lf 16577880243) (lf 16577880243))) (node (node (lf 5436219407) (lf 1144026466477916236) (lf 5436219407) (lf 5436219407)) (node (lf 17114325151) (lf 139649520484472) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 1153055654153191432) (lf 1843423) (lf 1843423)) (lf 141304358887615)) (node (node (lf 303139) (lf 100063611633688) (lf 303139) (lf 303139)) (node (lf 128107668971721) (lf 8265069196502723313736) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577798375) (lf 9002857866071852417044) (lf 16577798375) (lf 16577798375)) (lf 3244337)) (node (node (lf 11611234443) (lf 819742001653530654) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125297806) (lf 1004393987374891044) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218401956012) (lf 130854232637488) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3309929))) (node (node (node (lf 4899282953) (lf 116559776604244) (lf 4899282953) (lf 4899282953)) (node (lf 9076626847213796245654) (lf 1008898683561574440) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901717) (lf 6936714436824497684488) (lf 8120901717) (lf 8120901717)) (node (lf 134706416615636) (lf 1153055658179723332) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1677893651) (lf 1080987068958376032) (lf 1677893651) (lf 1677893651)) (node (lf 1663171) (lf 8265060179407863906358) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 8707709956493916209164) (lf 876645) (lf 876645)) (lf 141303352131776)) (node (node (lf 1026915284114751620) (lf 1144024264971190296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980235) (lf 8265096220299510841420) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487820840) (lf 828760198977306660) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522881)) (node (node (lf 1062952877763674252) (lf 7600977379558972555294) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510223437) (lf 950357389318963242) (lf 6510223437) (lf 6510223437)) (node (lf 16175194343) (lf 1062963868517138480) (lf 16175194343) (lf 16175194343)) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 7583834161) (lf 864785697729937448) (lf 7583834161) (lf 7583834161)) (node (lf 696403) (lf 17181696048) (lf 696403) (lf 696403)) (node (lf 62129722695729) (lf 1153055656971763762) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476787339) (lf 918841539252813888) (lf 11476787339) (lf 11476787339)) (node (lf 1548349) (lf 1144019870012129344) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 6936777487219280986120) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1693419988130267224)) (node (node (lf 1261056275853262868) (lf 86869471903768) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 15503794375) (lf 900825486644019264) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 1153024868229808142) (lf 1876069) (lf 1876069)) (lf 3408153)) (node (node (lf 26940786663433) (lf 1144046255204073496) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871693) (lf 1080987063925211232) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742763) (lf 1153049058962374692) (lf 7315742763) (lf 7315742763)) (lf 3539279))) (node (node (node (lf 10000343173) (lf 123151745310744) (lf 10000343173) (lf 10000343173)) (node (lf 4093943829) (lf 9371765736944066543656) (lf 4093943829) (lf 4093943829)) (node (lf 9003002018649834406036) (lf 950373883335802942) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419314385) (lf 1071986466035187820) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671480971) (lf 109964249989192) (lf 10671480971) (lf 10671480971)) (node (lf 12953575607) (lf 1080977171810222158) (lf 12953575607) (lf 12953575607)) (node (lf 761941) (lf 1153024867827154952) (lf 761941) (lf 761941)) (lf 2089087)) (node (node (lf 10551960965571011592206) (lf 116559775957016) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 114912455614661) (lf 9371900858127027437632) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676901) (lf 140747420860436) (lf 15906676901) (lf 15906676901)) (lf 3326245)) (node (node (lf 128105521160329) (lf 954857689606422558) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644900102929465414) (lf 950352989259120652) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194637) (lf 140748897255466) (lf 7584194637) (lf 7584194637)) (lf 3473761))) (node (node (node (lf 10134560903) (lf 89620801847326) (lf 10134560903) (lf 10134560903)) (node (lf 105015777091751) (lf 7822338313941447966760) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023635) (lf 639585917098639368) (lf 2023635) (lf 2023635)) (node (lf 8121131123) (lf 8781695117560772362300) (lf 8121131123) (lf 8121131123))) (node (node (lf 5436219401) (lf 1080977167783411747) (lf 5436219401) (lf 5436219401)) (node (lf 1441187619047702576) (lf 7822284278442500816950) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843297) (lf 1152999579327774732) (lf 1843297) (lf 1843297)) (lf 9445881521099733975230)) (node (node (lf 1368227) (lf 927847081589604376) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443769540) (lf 8265096218100487585864) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911047) (lf 1153052356423565332) (lf 16040911047) (lf 16040911047)) (lf 3424565)) (node (node (lf 1400971) (lf 7600923336363444011038) (lf 1400971) (lf 1400971)) (node (lf 44535523156041) (lf 122607895871524) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856897103) (lf 882808885621522480) (lf 62129856897103) (lf 62129856897103)) (lf 3244397))) (node (node (node (lf 92368171745412) (lf 11543707683) (lf 92368171745412) (lf 92368171745412)) (node (lf 105565532897448) (lf 1144006672785539112) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510288921) (lf 1153011673687425032) (lf 6510288921) (lf 6510288921)) (node (lf 8121147507) (lf 8781713142954398154832) (lf 8121147507) (lf 8121147507))) (node (node (lf 14295408787) (lf 1144037463741677664) (lf 14295408787) (lf 14295408787)) (node (lf 97926681115941660810297348) (lf 8855364996966898057270) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 7674728317161321299980) (lf 1892581) (lf 1892581)) (lf 3293443)) (node (node (lf 10847144904496058220550) (lf 1080976068271767576) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1679437) (lf 8855446073854818779212) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205353373736) (lf 1153019372147982372) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3227973)) (node (node (lf 16040419495) (lf 9371864810638310735902) (lf 16040419495) (lf 16040419495)) (node (lf 7584096337) (lf 950373881993625642) (lf 7584096337) (lf 7584096337)) (node (lf 140203773485263) (lf 1071984262045827120) (lf 140203773485263) (lf 140203773485263)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p32032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82c32140e99992325c0ae859d0b3e332c64781d502de011c10285da81cf33240ae854302e205d40158047009e012c62d8cc318da03a4073859f03aa323a074ccc9192e183c30f8ea3198e15542c840e7999214ac1c582f10a86170c3ef87e10dfa1c043bf870b060210a40558091191e078c65b82351dce3282003ccab1de232840cb8c97035a06ec6438cc70a9603a40b4816d03c6079c0f28cb7199208d411b85210c3e31b4666817701ce001c17884fb02fe330c3a08ecf0df20dfc113c7db0b8505de112817d0e821be43a982a10441039e64b81bb198e332430f852118b632dc0d68c870a96065c5db8bb9049a05f43a087430df21bec3a981770eb61f24110822709fa0b6c06780e70b3a330463281031996098413183d0849b325c0dd8cc71992187c0d68c870a96065c125824d198205dc37c8741040205fc02c8c6482ef1d4c79c416d81d206ec66381ad190e152c7788ca1032e323c7978f2d044a1d2c37d874302fe001c0b68cc90a421f3a0b6c1ad190e06ec663854b032e03a46478f2d0e961bec3a1817f000e0014000874d0dfa1f2c3a486f90e0e3bc46508f2f044a05a40b581ed03de32dc62d8235046e31b4666816d19863b3c1bf80aa82db1c1c29284fd0b36168c665816d01560dfc2e9416d8c5e333a074c1bb198e06b4643854b1de232840cb81770056011c027816d0096316c6618c6d05e2149411a823d196e33340748c8f1e4a3c8477c82250e9a0dfc1c586fd19921f2c27e859b0bb103a60748cc30a4a0bc42a5864d0b5a1764145837f198209340be87410e861be437d877b0eb60c0411384290c9619da326ccc318b633241da838b10e505de0dd8cc7035a321c2a58ef1194205740bb851f0a7e15142a18cc919863334178864d046e08f465b8c6d0f9e323c09c8efa8e8b1bf43a24efb82ba05dc2a28cc30a7e332464b8c5b076a0e2c77d85da8f9f3c8c2cf875109fa1c0c3e743d1886e10e42378363064f0bd403483d10abe0c9a778cc9702ba3bc4636804b1e7605dc29c853f0a86331c6648ccd0c3e3c9c0cb82210ea61be43a48f23191e0a3479ec6b3196d3c9e7788c6d02ba012c79d81770a063a641258c971e7a32dc1468f27191d3cf616d8cab04ae330279dcef118da065c0ae81d5191e32ac0d681bb1e5e321c663824b1e5a152c74c874b0e9a192c32986af0df61bf466687430f96148c0bf8eed000e319427e85a30b3e332c66481ed041a0a6279cc22105b20a0a79bc5d31e6b16a42d584b29e5f323c0cb8f2e9e67147401481930a3a00a434a8f31822a09e2778cef1191e3cc40f1816b1e653cc67988543199a090c1468cb69e6305740bb804701ea0a3465b8243199a3b9c265813a9de33cc41258f35195606ec6638c9702ba3cdc281853f0a8a05b477882311992330c1bf8021071602dc62d4f3782ba05dc009802b008e013c1188c5b1986144477c837f071617646644f35832e325c0b58cab035a06ec6438cc70a963cd4664859f0a42187c0e687490df21f442bb86691e553cd60f68f33996e090c7954f31832e3c9c6558f2f835a06ec6438cc70a9605f43a186fb0e963cb679081cd18b6167c0f78cc89e573334794c6530ce53c9e6558f25832e05740d681bb190e331c2a5817d0e861bec3a58f2118b6011c0bb853f19923c8e2cf81cc9e4302440e54f1f8e8620243a54f1b82ba3c6a78ec15d02ed3c6e02381769e330eec3834f1785e6013c2a283109e2b0bcc027854506253c4e0ac817c8777201c3a443b5877612941da4f1185e60c5401484cd06ee0eda787c7b70e153c362448f0b899610fa784c7091e0f1fdc3bf4f05871602ac38386f90e920742781c15d02dd3c060ae804f0a8a05ca77fc7df1dfb1fdc39c487390e608e46558c7902ee05c464b81bb035a21c46634efb8ad221cc0bb853f1992081430f8643156921c664385690342288c438802b008e05b462d85db1df2323c1028ccb0c322ad432185ad0bb13be60488ef51def1be43a481ca9deb1c1c0554ef38dfa1f2c27e4ef18a3e14fc664859f0c3e0734777c5c30e92201c3ed45db98b6033c63245d78bae14042ed4eed82b601640bf4eeb90361caa774c5370b1d3b9e329867696b331e465b823f18d92d367738b4d169e0f945ac4b4d87f20fbc5a64ee787fa0fcc1f58b729dcb015c2a5817e9dc7028c2594ee18ca63b7e29a86709dbb1a0434e82e10ffa1ffc3b84edb89ae13bc27686dd09620f4a76cc8010b331fcc3c545978b3213fc2cb4ed789ae1084243846e98f706840cc8c7a9d77136475d4ed586a20d042374e399daa188c3108e389dab374c30e8dd49da73b2c3064ed185360da635886af0a390d8e1b4845706c53b3e17984390a820c52766c15d0a8a05da765c5b10b5e12ca764c7bb0aff203c3d1457d8afe13d42be4ec7901e1eea762c36d071d3b0e1bd83da8893113c22486c69d83136418e837308020f5275fc1d504293af626b84071d770c741ec4eb9863a135c20383d49d6f1ab43704eb589ae103426284f29d67136c34986ad0dca081414c4eb18a8e168c2f34eaf821a0532756c5350b1d3aae242869a9d53133c23984b709c93a9e08581409d4b12e41fb838e9d47332c6648615192d3a8626783ff08fe13a274fc4b9099e0fdc270c47f09c13a7604e84b29d37056c0e64e9981de08c274bc15702cd) (ReplayFast.packedGroup 6 0x374460583ef07f212cc512837314453e761668e2a9f37287450f8f998d460a847924f97943a28b43428f959452133c23e8923097613943e087c310063e4e3348eaa9f23090c08f4f0b88423c2a7c7c49d1e713e3626b8413091613ca3bbc7790eed3e2e410879d8fe61e727c4c07502453e1e03a8cb49f0b19a434d4f838bf20c741b983d29f031b1c79f84e49eff12042b6869c9ef70da47bd4f7d884a12ca7bdc2c5052e0a641158f2e9ef3156c2c94f7788960cea7bac6a31e713dce262841109e51cce3bc87329ee309046bf47658ffe1d927b7c7bd1edb1ffc3904f6b8b7e3a4a7b4c4c71eb9319663281409ecf203c40686ba9ecb088c14b4f25855e3c9479d4bb7976e20627a4cf490e553d8e35586a90a393d1621286a90cb51cc63988f4505bd3d8626d86ad059e1b927afc421099210fa7aec421087d3d6e181843a9eb3108421d4f578f861f02044c32108dd021e043800f01113d56305849b07862892385c5550a661c2a7a9c21f0bf628aa7a8c4db01762894166860b0dc93d3e30086070a393d3620f80fb08613d2e2fd86dc8be717b42f9851c9dab0a8476a4f4990361ee26ddc479083e36ea7a3c2dd0f823d163e187749e870a845ac4e6d9cda1e8a7a0c6a31d523ce479fc7b91e7b206c40c4f3b89a61a2c15786c69e73134c34582b30d8d3cbe0f0851c9e5b0a8435184d302a2248c4d1810705620b743b6876f1036203c395880d02823cae24986b89e4f1b1c792c81910361db416e4f05863a0d9a77dccc70d713be6407880c9def11e420f84bf01f636ea763c479083e12dc07d8ec69de31ea43e188150d713b9e3d18787901e1e1a76ac6b9198e3aa23d2c7ff0f493b3e20f84731d8f10c47648ea89d47134c3518b590d8e2034736c80f103936ee218811f199b1e8c407871e99970b3436f4cc98d721394663cec71019330e32e86b8996f1f0c3984c8f89ca321e34d8c6d8f821f0c4014c6585ba2ee63958bb790361db25acc6a30d71059e01d816690e71224265843c90e31324181843c8fef121409147e38a4e183c0ab8cc1005e059c39b88090fa615e42a585471b7639b410580d31a4115962b2856308dd1f5635687cf8d261b7a036c15f0aca01b23e5c8030f931f0c39247818a6616423bfc5371daa1652146c77f051a32da3bfc00b1942001c1198c78851b002c650800718f208e4146400b801632aa3bdc5110ba91d6e2d181ce8e930194237474188ae116476d41cf812a073a39cc3bb0e691c1e0b1865304611c060b186590461192e3db8780887303a439a43158a7619ca146c12f18d909362a5857a839b155c28e417d864200a2073c2f108560bfa005cc97000e31e40058199190e065c12c82848017058c0038c7902ae05f412c80e7191e09341468741032a32dc0da8707198e07343258653199a0c5439a88070e921f1c3ad800b012a1c046654315800e31e40ab843902cd07360038c7902c6055c74c81cd18da332c01b820b02ce319439a80951ded0a360038c790a1615842ad8ccb198e149c0e6424d80ce1dec6328653062a3332073cc9702fa07fc0fd828d1996330465b80e70c1e3a8c30c8cc70a6606d412641cd82c6001c63c81570b4607343a687f70e72059c01b8e9918d91dee12c8163003608c218ac00718f214bc0ab809503961d343fb8739062a059c65b8439848a10e2005c5a30a8e002a3a0c3150e6a201c3a48741012a31941058ccb0eab168c74d40e7862a0b6c39b80e704411d06003875b18f105f60038c7902ae05f44038735062a32dc3838167006e10e60198c6d0272316a18ac00718f2055c14f8241199a194c18a8cc90a5a059c5ac803b1986150421c8676862b058c3298755000e31e40ab8bb7177214ec18a816716b214c42938e991986331c12e82f3009a10e476a8312862b14ec0038c79005600ec01b8033198631b462d82f308720c520becc87192e1dec3a48741000e31e40ab824b02fa05ec27c854f000a01646658c65039e0814647477b990e058c3bd82310ca633340038c7902ae1dfc647828d048232da3bfc7490e8207340e584f9000a05fa3bdc74901de1dfc0038c7902ae07343bd477f800e31e407787490e82321c0ab84f902fe00143ad877b991e0a345ac475b82ae072a0bec00718f2055c1258259190e06640be475584b603c4118474b8c1e1642393c48908dd1c2e31685928e0f001c63c851f0a5e3caa382c259050101b603681948e070134767470184163192005c1cf001613f237ec7f70fa91bee15d82948df3206c3fc464d8a7e17522edc2f3062b0ebc18a43ab87560e6c259459b824613ee382872682eb057429c817487a314fc145c15d02e909362ad859083c701a423741d185e60c520b7c15d008e07ac0b741718b3e056c0e840e790121d52003c0e7000d05b638187e281d3201c3a040e782b2321c07381ad1955039e0ad8c8f02ba039c29f81e702e1039e0ea816c800f001c0ae80e70a7e05c40ba81ed009632dc6368243046a33347948ca081cf001c0bb8cc302ba3324074816d03aa323c07381750056011c62d80911e09039e00380e7199a05b40ea8c8f01d2332429481771986325c29c8cc70c3e074462d81eb1e790746048838b1dde07420bbc15d009e15140ba416d9992325c0ae8f0102e205bc6618539008e331c62d83b50c3e0e2c55a85db10e2)) (q (ReplayFast.packedGroup 6 0x1d76407875c893f206c24f476b8ed61faa3dac76b0fb11e0e3b587828e1f1edc387471b8fd21c6a27ec80709f91ece40387e489fb1f1c27e47b18f9a13f224fc7b5093d11463d884508f5f1ecc22847298f5e1142095c72902553d1629a8672828313540a04edb88fe138e26784e2943f12242648a1e8d97134c3654ec38d0a3aaa439c42110e51d6e0ad875a9d6f136c75b4eb589b23b0a186c2f306190c4e17983128cb7109432d40f3884e03ca0b9c15d02e506560af819489e7135c27944418842110221ec42108790df617b837c861f0bcc187431185e60c421eac4d907a90f5e26c83d687a713641e943d989b20f621edc4d907b51b9626d86e48dbb136c36e46e189b61b8263cc00718f132860058ca08463058c1184e9982c63a6236fc4db0dbd1b8e26d86e29d5f1a347a2481989163ad237fc4dd1d5d139637f84e48e4b135c1b98fd08dff24dc21f8a9d200201cc7fc80870e4a01cc7fc8a91098e135c0a889b7020e1bfc40c84f3199e19f4340845707d62a7c76d8a948e4b01cc7fc8a910ae612143738a9f0d021c9434e4ff9890a131c7c686e70cd22a7c7fc86811f69400654e843f153615bc49b8073090a3ffc392c8030f861c947fcc1511ff2048a7ffc6690d3d3ff60898ffb85a2053626e814c945b16e417c80a7071628b45494ff9820e26da517c4db145d3fde18f846e9feb0bec19b4ff3827e126c1e04ff186da0e327f7c01b02053fb608484e188fe133c0918f6f09c13fae1b983b69fcf166c3e247c19f361a6a390c03d00fd139649b8a9d153212ec334843f08fe133c27287c10f7a1f0c3ff88030e423f9a7f4c50b0b213f9e34d844f1ea53d6e07d8f5a80f315cc03c4fe589b20c742374fe3848a36027f0c6a3153d3f7e17c83609fab0d242374f73902a1e563e1879499971de440a478b89ae3dca3c3c3191d8a0cdc3c38790887714e42c9433989b61ab46654079884201e42428fd5089e112c09187230e4a1fcc3e1878b10060ce434f82f90cba10ea7eec7f308961e2c19d4fdb899e13927ecc6850d353f5e13986b89fab1084242857310321a74226880110061fcc3e1878b0e4a0ce408d82f901ea10f240cc48500f215cc406c1230f961a723d1c6810d46134c20f84770cce1a5c3fc87fb1036203c40c87a3101a1b1421686b50bc20be42dc85bf152a2a4c1b98fd3898a100c1d84fd18bfa0f4a7e7c4d5020e05027e6c0f502352ede5db82e09f9703d47ae47898ffe1e227e4cf6f02353f1e51381229f6f0f7c5594faf9036134c40c86c69e97136c7a54fad884e11ba76dc5f91db53e9e34984db0bba0b4c37247cf89ba0b543e74f95814e0e42217c41f085d3e0e51582e29eb719ac6dd4a1d89aa3eb23cbc31906751bfe1ee84d51f1a102c20886ff15222a54549878501760c641b6881b0f2d1bfe7c6840b1522287454a400d801a1edc37f4f55820e047a7a9c07302453a9e26a82b31d4d3cb626d8fae945f0f741f683f7152a3e0c54947a98b321c8a3bcc7c30f511c663bc87188f2f1e5c1e0412590361e5a08dc125088e046a516c40f076928ae08f8a279eda1dc250fc4211eb521c62108870943b15cc240807706320fac19d49a38f8a248e3bb82e28fe31fcc3f847e3833632423eac76d05c11cae2048eba887f1cac0a9872b02a2268c4918107143e28b43f1812f098e135c50e82890cd23cb477b8a2f144e1a4c16486ad0842121c21f843d0faa1b94765854109e21b9c7a986730baa28ac6e8850b0b2238e2632c4d518c93d4634d827384e620323f1c72b02a61f8a793cef90edd1f8e50f8a1d0fc628bc349872b09ae0b2435686e51ea60a241508dcc9e030b247598fc48fc71cac0a987e29b2f19a4510c4851f4d1f8e5168a1f0d02134c3958a1d02a2268c49182b1090a041c7db881b0eda1fe438e82e10d3a1fdc10f856900e201d406f8a2b14420b1420983630fc63c046cb4a299f4a1a6a512c4d31e4d1cae7ca8a2f143a1a4c26d8a2505821ab437285dd0faa1ba45158a29145a11f426784bb09ca1ee440d87970e56053c4d18923020e3d441ff8f55027d3e5651686811f29323e23e84cf097619a46474fc589ba044c0a64fb98d26136c7dc4fc386e612ca7dcc2c91f85288e3348a22944b2874512869309b63ee47e1c7d50d5a1b947dfc5fb0ded28965168a2f0d023ee45148a1f08fa133c50e8fbf0562268c26e8113029a032451283ed09d23f063e087c310063e127dfca2d0d0211f47c04fbd9f221a6a7ddc47d1d5219ac6434fb9858a28727c0c4cf09761a8c7c04fb78e5620640a0849d0d8d3ed63e5869a84e7203c3fd427184e211b41394f779eee1a5a7d9c4a7052d3ec620f866708613ebe16487d49f5b05045dc82e09f572edc16f4fa98c221ad27d2c57f0ff53e7e335869a99931a047514a23899e11f425d8cc8943b288c5168a1d0d0a3e944d184d50216054c514892308fa12ec7cf84e50f821ef43e187ff10061c8434d81230cba199c03a8a2714423c362108f0c9f3f287451684850d0a03d47cf8fa7823e1f2c7554fa5829e288a7d1c41f05f610b237cc6f904a11d8e40d87629f431fec34d4f9f8cd228b27cec6011f2d1be637c87629f373cf43fc47ad90361eb42284f978d1a1a4428e4a23943a287c7cb84d7098e054414389a3055a3e6c51786ad1f3a13c43738a2b043e) (ReplayFast.packedGroup 6 0xa405086ad0965386603e84870842135c349881b060e0d541a18ed7021e00a405084b31ec61b440c485669b372a7433489370bae2a6c54985bf1d0212146cd900b1ffd366e54d8a930b7e175c18383090e06401c3398f1d0ca6366c11c8e189dcf1fe43fd8eeb1df204fc24e86b48ffb1ff409688709a4b206c82047a3945a2a6c3d183fd07f20fbc5488a93152a20641b9831d20620f4a3d1c429145a054454d8a9d0cce1e8c54985d70b7e19d47404d239a4a02ec54a860b1d751e8e54e8667097e24dc23c8429136e131c54d8fa7152201d42b6828d0f462a7c19e82f91fbe348c02e80cb01020dcc01e83b29a472a6c54e8a910ada3b9c6938d230a6a3ab428586709dcf02ec54a83730c160f5a19ec33d1dce10b27d3ca9d0cce12fc49b8479020e206437790531f4e01c48258a8120aa3d327efc0af209d3e9e05c848b0cce2a6c25f893708f2041c272886d10de3f7c5409055085a0be41b183612016162c2c28317063a3ffc7b18a950ff23e9c09283c4a0ab02e43d087a51dd6204409f849d0d720a7c3ee5053953a199c2148ec1152a02ec33a8d26a0a31cb43cd87eaa09741343e58ec29fbf11e420f810709aa1a1476187f90ff61eb42bf83171fbe10b2819c2b320663ce2824c44d0245411601e80b70032020281dc68109a528be0898a2f01723fea7e5c65d1f950f3e76583cf06f931e607d9014945b055449b8a9908fe12ec81d8a2d15260fdc27187bb0f7a1f1477c87b70f123db438c8a9d1e2241145488075209a2a04824814d01720384053902d152e31e4265805d010200fc021813b087a110414f84590cba1ae435e86a10d460e2c54f83370dca0c642fc8a94a05b0bec8165045926e2a6425d847f07ee138c3de87b7153a3c443dc812509ba1394436886f0b1a411454b8421099612243348ec3150241240a680b9145e11bc1af86930d1e1a5418386f10a3a3b2c3235045897624dc23f83f709c61f1438c87bd0f6e1eec77c8667200240b454082f920920d8c0a68071017203841c586bd0d6a0a7c3518f01153d32861b68ec5019a0f02517c317063a4112516d03b153212ec49b847f145a0fec1f68a91152a28bc1b9831d153e0f4c35185dd1fb61ee479e86c50d022a72516c4cd20762a6425d8155126e11fc272886d10de138c3dd87bd0f8a3be43db8f6d0e3228b454b8a9d1e22328405c8ed5152201d463c80e100ba029c040803f008604ec22083b5053e19748254ed5899a163418184891daa0d8a827c3770765328654e8a99097624dc23f84e30f7a3db43db8ca1152201d40a690491502413608481229e23044c3348f1098f331e449b4ca1953a24dc50f865d1d863ff45404c79994231e411c811a9dab21c403e807b025a3b52516ca99097624dc23f84e30f8a1c643de87b70f763be42668a9d0cce400480a902d150203d417c8113145a2a4403a9049029a02e407080a702760ed414f904b8b721af2824c2ab05aa2a7c3408f80945b2a6449b847f153a40b417c901501ea12ec27187bd0f6e400454086670f8a1c643dd8ef9099a13942c6836300e23ff405c80e1014e28b409d829f0d79411e18c83c0a0772a6454d83ff20762a4c2eb85bf0dee3a0a822d0191529410e021830ea0772a6425d893708fe2a6c1ff84e30f7a1e240aa903b152201d454e856d06760c5c18c8a9506e603241ea504198f6020281fc105024540f62b68f76a07740ec54b83030ffa04b4439503b95322a6c1ff8429153a1bdc81cc6670cea3a1a81bc37509651ffe08a87fea06b16e43215033904632dc0a250318c161bba817c5fd07ad40b625b86671d523b26764842ca0573bac09f5029879212ca813c50b0ce504360868028a04b0aac811c68120431a8c26946278b7e189a80fc47f099d40762a083109f4b3e94216467b86e60f4a33ac67b0a0619d280dc4790cce12fc7d0c4311b7615fc2278fa0a0330db41e0501789360f0280ac4b70cce404e2718ec90861404608680f2a01f178454f400d801a1ec2806c5370621402e2b4856d06c62a42804cccd02393cc60c08216830f061c7984ff39fe61a5a803ca9b1526175c2df8d5aa00b15a4801c181038d40063338ec29fc73f8c0914ecd809e3b327f1cf6d1fc53fce22583349e47132c210869b0cfa112c3408a9f09b63c8a7f1c7bd099d3f4677587b9099d3c8e35682c909661b941b585dd0bf20efc54a4f2186da0efa788cec315013b961cb84b29dab0ecc07f837700513b3e07d89369d670c741af4c7b807e010c21e481b822a203e031846e9013130c27948078b721ad23ffc10f00511ff62648303143e0ed41d9853b06ea17523f9c04d1e211fae2688ff28fd312ec76a47e5896e3b3a3eec2c51d651f661218fe282cf14c40b341cf82b2073a3e6c19f18f51f0e0d18ee48d8f056c79044e982b63c8a0a1c4d5028505ee0ac817a899f133c274417f82b205fa0e5c15b0395074e0ad81d285fb0bc417e42ff85e20bfa180c2f106010f0626883c08863107c218442d883e10b2273c4cf09cd134e26986c6827f135409f414589aa0512364c4d30d911b1626986c48d9b134c36643c789a20f1a1e2c4d107890efe26883be878713441e147af8f861eba3bec8090ef91cde40487368f8f20243ee47938fe61e4a38bc7f30e2d11463ff84508f6f1ffc3fe475f8ffe1d7a3c8c80f0f21))) (q (q (ReplayFast.packedGroup 6 0x1edc7b68107024601cc21f827d150e19a47615089a1060bb433a866b1c12087421f827d210a2a244a090878d0a04243d150859d520ffc3de87b70d361a1463c8934a1072b3c4a28ac92103139475446058f061cfa2ffc6050bfe147283fc53d06213b6676c8696a07f1a8c81f880b0d6941f605d9046a0f702dc00780ca8f2b1e5441147af8f5e200a829d053027d41e61bb83b8a0ef3d5c7ed50758ca219ca839c6ad0dc941c618e83d2a0df15bc34f506d89320e42835c049061d41a62a08312a0cf0c647905065862614f41db5063829a418605f80c3005140be2028373205d417e18c87ea844f13f4113505d85921b927bbc7bd0f6e1a7a2b9c0770ae63dda82dc18300dd3d267a484e2a0b31a2c81050578a8a074282ac79d0f7d414e22683c0a09f1784824c3c507861134820c49b027d40fe79e812520731a8c2f086c508960f1281ac061038540c617c865d1eb1402e23483daa01328a42184fe180920c42791c6591d313c4666586b49d9f348c4104a9b877e3e2c362411d820e02ec08e8a999eda414254bc4e30f7a1edc34d844f09c12a5604c80b69523182c7984a818f120cea517c107136f03ec804833c926f0e4424c86b489cb1eec2bf833d897e03ec54d4089926e1394548848300ea022419e83dd145e2a5c2658a81153213b42058151152a26dc18c80bb020e41443c48f6d066e047454ec2f901ea10f2540ca2f152e24dc2728a91090601d4044833d07ba12ec27187bd1eda2a747e684830976138c3de8f6d209a2a043c487b70f7204942658f23153f120c32e844105f22a4e8248336945f12fc54e8667152628bc54c4a93926e1394548848301120cf41ee8411081605445498a95136e0bec18c80bb020e10b43d29050945f24dc7f0833c8313062434a856689cb022419e8413153224dc23f83dd081e2a4c25c84e30f7a1edc3dd8ef90f7204942048a9506da055426e84e50b1a3b3c54e8f1120162a5c21084890cd23b0c5408ffd145e02e423783c30d26177454f86a30d6a16e4320500b81120cf42098a991fc224da767c33d09e20f7449b8a9908fe133c3de8f6d02aa022431b8ecf152201d4378904d15021a4c7b04ed580860202767cecf152e108419e83dd126e13c454c847f099e1ef43db87b9024a055426e8089081e12245498a9d0de23c443348ec315021a4c517846e9d9f24dc19e84f1153212dc1ee847f099e1eec2bf8ecf153719bc21844eb8d260b543724089867a3b5427684f109d62a6c49b8089152201d48058a9508062a4c2eb85bf19a641147738e051a122a5c0678c7b1a5a403e02e8080a01724dc0448a9100ea120c54e8a9b0ada0cf476a83dd06320cec3c28eeb024a3ffc0a889b6a00f1a8c753c6811d4d3ffe08387eb81761faa7fdc6ad0dbd3b9e21482fb208639d2044c33d1daa10342eb8a9d02a22a6c19e8ed5081a2a4c2df84f1080e2a541b684c109da13ac26b83dd126e26dc08380bb0cd23b9c7618a8101121a8435a880b024a0f0c2f08f2d153d022654a89b7017634b462684b30142032c1e780891d221a4c8074ff98f3a1cba044c06501113f861ee8c7988fe31e276aca9b067a3b5420c8a930bae107437b8a99126e11fc19e83dd1fc2122454e8c79152d3f8654c85bf189a24dc23f833d07ba12ec27187bd0f6e1eec77c8155153a3c443348ec31fca1ad454086931fc13b5619e8ed508360cf41ee8155153224dc23f84bb09c62a4403a80c90f7a3db4826903f1ff62a0276aca99126e11fc19e83dd0976138c3de8f6d0f6e3b5454b848910e2287c07a865d153a3e9e08f8f8f889e1a6a76aca99126e11fc19e83dd1d9e405454e4ea78bc21b12740c043007a0ed2666cccd0235386624c86c4945b127426948099dd63cf43e3cf8f1d4d1e8e33580fb14411ca624388088e4b14741bc85ef07a5107e2ce85210af2170c3e387d2867b107c548872515260fcc49b8075145a1e8c2638a9d090a05444db84e50e5213bc3738669153e412c351868115020604162828d067a2a5c63d808100ba085c2ee85fd0d8a2a54410836d0176348e3ce83c2867b1a8c26082fb067a10b42b487a10f4a3cf440886c50d6a177481a472995262a442798ccf090e2a5c17d90431ce11c9620f8a91145a05444db87a30e52115c24384ef1a460fac3928a949b371a8c692c6810d89348e54e9039152d1ca649b8075098e2a74242810709ae13943c586690dce412c54f8a810d0206043948a9507d60c6405d905110df1edc34d4729858a0dcc2fe83d3042211ac234845d04f60a4c259441f926e28b43d184c7153a12140a889b7020e1394245858d1f1a1b9c54f8681083e2a4c437872906cd21be26a8317063a2a541f2836d01760f043cd879f08a21ccc24b813e90db3ce47cd8ec2883f28b43d184c7153a3e343738a9f0d02122c33484e50b1a24dc2428151136e041c26a886d10de3b5454b84bf083e1ca60388ff8883f107c1b38363062e0be4394857f08591ff601f80808f472a6c51684d7126e131c3d18a970842121c4048a9d0dde121433487fd152201d41fe828d20962a043498d248ffb28b43d18a97090e2a6c3fe8a9307f21e8c54b8a2d090e1ff454984c1153616fc2eb8a9d0cd220243778421126e05444db8107098e135c272886d10de348c05c8ee71d862a043498d9b103601f470c887301fe) (ReplayFast.packedGroup 6 0x1cb426a80bb0632114424a83c0a29f121408f4fcb890a3f2c761514d89320efa7e5cfcb023d1e561b685e107221e5436250db8d0a436a8a5c6530629452665f914781a6347a8a2c6730a8210f28a1c4a7053145063398440a27f1a8c89ec69b1f361b1289dc37b005144e61ec913788d6053289ac48910e144ce2d5837ca26312241b3512f81e600a287ec045009210f2791c2991e460a5287acf970dc5439e02390fca1433d8c7cec6df1f3a1b827ddcecd03893e8623f8fda9e8337ec06c8d0490db149c74b843902fd1396272886d02a644247a08fbb0cd612dc07d8fa09f770bb41728f4109ca21b413e8fbb0cfa3fec8784f4185ca3d027dec20502993d060a984e5221221b413e82ed1e813e067ed87bd0f6e3db47de4f418cd212ec7ed87bd0f6e1a6c33e8ffb21e91396436815304fa1394582910305d2053c5068f4121422e727a0c6ad21cd36ee3458f8089cb21b40a9827d05b20a946dd8957029e247c7a084e513411f9633787e49b7709f40a78dbaa25b08dc128486d82a609f44368999029e2e546ddc0fb1b7544ae05880288c0b181417e4e6f8d3609cc35e486d82a609f416c886d131e254c335814f12360a9433a82e505da39bc4cd84e58d5a1392436c15304fa21b4896866b22563bda896c14f141144ae084814f13a521b60a9827d225604f443686ad054a439e16c84e5a1ce1392895c1070cd63bda894cc871fb5449e0ea81f6a24b0f2c20c512386da0f0a890c65d144139be1598e6ea23f075414a411189621b82086c111021935161198d44a23b11dc240896e9453199c514511b8bf6190288cc5d7222f0a8c87347af86321eba514ca29085943ae07d90eaa22b0df4259411d86320472778cef10861444e35586e48ec310c43b0824695f72c3c2df8afa9fdf003c7f751118096443e2a18f1ca21b00440108102a21311f4884510b809a074208ec07502393cfe79f84e2a21311dc242898ea20f12f421851018ab2155c23743d5a2020f52882c4b70861440e4c9847f1729440610683d28cef150c33b50ff88020eca874c15b02cd3dc687490ff1ee2385a87fc23704763652874cda521d239aa868d0d109c543f629f81ef1e3943ee084811ea1f311dc87bc66b097a4022217c2fb085d332e6658b5890db263c5cb8b0114121a8c334886c8f8319a435187c109a543d63408685160d43ce34d8c6d98da138a878c6810d0a2562877c6810d0a2c3233fc4850cfd43b6356909d0dbe195c74c50cf8ca63a626ddc4bf0cde433c6dd810713ad43ae25f90ce984302540e54be797ce30f41198c20a1d308cc70f50e7857643960ea8298a1c707540f850e183aa0a6a86fc1dd0a39437623b8667097e402286dc10914411d863bc8760a1b30c742048366a1af0ffc273467f897619a433f8fdaa1ab0c240808872a16342c41af50d382da170a868cfaf0f71433e084866f1b75433613e82eea197004404050c980e60392863c09f0051431603d8028a18703241ed50c18cd23e9a326c5ad0c991e8e04481530f4542fe20585fd0c8d42f634990aaa177129427950b990121ee285bc2510ec61c7285ac0610e4142ce74c82310276008400980b6a163010c0e8508985ee12ca3d1d08909ca1e8c49f8941128a251c33386812103321c75447a38112053c8408ac513822b4456781070f4542068408ac9159642be25d868120033f047ed44e581124224272900105821a4c85790ad128542be3498089058242bc8568acca15f1a4c1609081158e42b637490ab8bf61b8a800d001214e250a854c4bb213f0fec84f5001a002429c5665001a002429c5635001a002429e37482bd214b17ec75b500195162b4c8008c6d1d51428e17c83b2945f0a9451750a18d160acc7c04a2f85760bba2a6c4b709c51396044815309ca02248448941158a15345538075029e28bc4e04f778cce412a54bc46d029913962a6908909ca2a5c49c893f0ada3aa43338f76952f02240a7854d152e26fc55284bb07fe041c84fc07509c1139684484e5128942160c0818704e2420e11480289d43063401444e59592139475050058cd2426254bc3ff18f11e8e34087a28ecf1d9c3b28cb71523207c3e3482b8d021a6a414c181038501f603d807d0051162e2c2858b0a3919fe6368ec28a9b022484490830a9a24fc5628ea10f7a1edc3d8867f1d421ef43db83ff09762b248378a97087e1a7c03890048f6319a4564467f927e2a1c7618ac88b7b01cc270454d8112422484184bf0cfe2504754866f0f721eec3de8f3d1df21edc3d8854d1e5a251c84c89448a9b2504844814f121a0a9430786ed097e19bc75487bb1df21ec415c857f086210b401c87bf0fe21ef43db87b9024a3bac1ff882b10520ca434986ad128a19d437282990a9a177421f85bd152204fc08281ff04f12a4624d849d07861ad449e85bf1276100471a47b18cde42144a2467fa10219bc07d833d0f5615fc27d87fb1f4e2b3a2dec0b901762a4449e454d843a15bc31486970c5616742a6867f0b7e16f43d8864b05f942763568296a1371f2409150998d461a0435a86970c221b12820c0bb20820f0a0f0c1e10531425e05d80e0a12b02ec09f5093899a12ca848c17904a5423e1608f630dbd423615f82eea11706946ed5089a11224fc23f8ac4a11311e42398940a107420c844893f158a3a840a787bd137e)) (q (ReplayFast.packedGroup 6 0x2e3c2448fe49f0311f426086750cd239ac90e8f810d022e6a91bc4c108fa3f6c3de87b715aa48d6334882aa45f48bc160837f2467132c210869309b61ab4839813b053212cc2d9809b2463182c1be4a5780ea295a917d1f5245b48745634a3b88fa13047ed87bd0f6e3db451d80f51eaa48ac4aa4a3b898211f47ed87bd0f6e28ec915c6851f0928ee260847d1fb61ef47b687b706fe255408381230cd24874038869b0d322c0c33e86810ad20a9421084cb162204ec26d86ad057a3fec74e829909661b9417683f7147616d41be83c9039238d42a181e51e3528ee4aa8a3b020e477a914d0750ce608ac14b52279e2e1102801c27d20051a7624281230d3a01c42b481c69edf3d547b78fa0a44b0a8416e8c650ede1274911cef924430a8433486b8a43f3c9c35b521d9c72113c7ad4f058916101c7824e4989e23922714c4f11c513b761588faf088e3b7290dc219087d48661b680bb027e3fe41e052179e4e0b8a908c2ad020e412c76187f9100a3bac3bb9210a42b041c1588faf2046207c4118f6d196e1fdc0698144a4270ac4632849d144948460a280d305c141b6248906ca41f150483a4f5b897a3d6a906c0ff020200a27d7c68105620b8450e876d093a3eba862c48b080e0c741af836700864312905c669241316fc35b52079bd613c46f052059cce13c472b52039ba213c46ed52019c8613c471851ff890a1a72406c485101947f671084f11c4d47ee4e380bb158547e634084c10d4619a42df869704e709cc35a51f78b0616247b151f5859a1ab48f94ae78d0a1a0457351f3854e439288ac021084e44528f8c36706c214dc0e851ef80ba47b601e8082a3d70b3419c8fbf20e53e7e23b8f9e8d331a64222869ea3d317f483851e78d02130433482a11d453e9625e84770ada0bec7d2869e991311dc6444eb581823ad28f2c1df03aa02da8f1c68105623a8a75dc5fd1d754786349868d046143de15086691ea138e624280fb21ed10be25e842e9ac738e46b1513f8d0244fa77bc66f1ded26de23c89b6a3bf12147a9504b890a412a816c47b205941be242906e879f12941e75033821640ca3f4c66f0fd1477601f807ea02712dc80951958b5a4652881d1092205476e242904ca2f31a8c79d516f8aaa45e288ec4c522dd3f7e242911c867b13347ef416788f20cf20abc15702cd1af624386bca2770f641eb8325227547663f8862aa3af1ba417745f38d221a347b185f30dc11c9e2108726a3ab108426591d389660f3e05083ce9ea31a047a88b589ad30bcc28b8505099635a2778c66f1de1474640e8fd39df21ad23cac3e30f2939ee77c8b589cf30bcc17b8fd29ae7121c2618f589ad319cc7ac4c898cce3c42637ce791bea185473d47cd98de35cc3e68d69034a32226d5c44f028135ce6378c991ae6066c6d551cf899610f28e6c89f05f6228a8bbc8d9118e0bec47a4f11897e3c44218501587f2189a759c4091d651af6261843c8b5f15542d7851c8d6f1adc24886bc989f11f480a4a4f949e269c1598a308bb7012429e85da8be317dc2f8851c9787136426b8c41189e45dc5e147c382c6058414d415982b21f0a5d8c06100fd2ea65d48bb0a2e7011c8b951cb8a72011c0b951c984020a6a3aac3bb0ea9471e21c817aa37f136c26b86f097cb06dc8df4bbd895643925d4cba9177a06945f24ba9834e2ea28e2c55b181930562b08194981b18e43c04bdf981a2f7c0d28bb497bb0d6c0414bb197ba2ec40d48c14a387156c0ca51c180c201741094ea183ae3a820b8c52b02e146fe2ad8beb80c206525ebc59f03a52036083880c975306ac5d44bab97562fac5d8819b17b92eae5d58199033e2ea25d5cbab034a2f5a8dec59d0b852fbe8de91bf17ae069c5f751bf834206645f251bd97ba30540ce8beaa1c312ac87051bb80ae46a28c6c59f231946e604a81d2a36f03a478951b58b46074a8d9c6192363151c2bc51af80b246a28d6c061005146ae02c817ea353153c0bf51a78c1e46228d2c5c90a39468e04c80caa34301648cfc54b02fd1536239854ca33b1ed43a3519b80ba032a39cc73903a5308e6118c0d034e2f7a8ccc1a7035232428cbc02f1d2d465629f81e70bb1464e29691911dff3bfc2e1519180663a5a8c7c34f1e2d13d627a84f90b85463604881d29a8346346a0823f1aed463611a82331a653f4605d83ed1fa2050a8c5c0c91ff946262d385d28beb17d419183d28b9713241b984050b960c2c1d8518786aa14dc0218312a12f0f9484b518588f60f9c271518388f6133a8c0c4cd016a04ea8bfc82110461e747ab83bf0886138a717c0430a6e0d541884d639c62374430f8e2e99031a0489e4c718652163a637cc71034e06840d58c6e98e331c40d4819d190131c66b18c70a2fb0ca417e517b807e02128bcc62d0f0145de1d48418a2eb007400f8f96a2e714fc0b9501388e6404a8b8c7190f8945be20184f2a2db13941424f49819e03747a4813e98db31b434e4d638346358a8b5ce111a8209146bb516987ee0ffc4bf516786be06fc1b051658786123c271516381ea44d28b0c58d21b1457e25c84e2a2bb12e41fa84e2a2b711fc1fd8075099e3dbc8265159882a455e32483cb0c8145560af815d0389454e025804f0879436e2658f58a17342e47ed4fcb8f6e3db47e548718912287c438865d01ea436a8a8c72f0f3a) (q (ReplayFast.packedGroup 6 0x1c5e48d8485054a0ae485e8a150d0238e450484cb0276493c05389ef07e601d43408669227e1a6c2ee880113821c5c07080b91d7d23f616088fd12a6240c801912ba17a266a801d003090244249278970a0070ae41528669107a210489f85dd128207548a182950422085409d8229031a026489548fd8582240c91e82a5200642f447e86810572041c2428669227e1a6c2ee88030f92048c8ef807514aa2a9c0c0924783aa08428a2c6691f6b3ed4091509b899629e68a28f0a91fb0ae4083848516ce23fc47e924707e601d433484cb024604ec39184fb0b32201456885730d3602b40588a790cfa09f48425003a17a493c923924f0cd21a0408384850d36200c3e491df0d02121490e8a6d0cd2163434d9003100601c484d5247a43a2e5a91ec669020e12141bf921d16021084265923d15da01d409184fb100a2a2434d82a90bda43ba91ed21d16023c34439830720ea19cc32982a5243a2c04242837f099610842f68297161a43bc15587c0a1e3031c01450ad9f82138a160c2c1210711f425c86691fb61ef43db902d8d0a4932812c4cb08812e2632085fd0829273e2ee913e8583240c4e782c11712243c23e84b912260fc427187bd0f6e42f491a892097130b0448189cf171242f423e84b9204a0fc427187bd0f6e3db4334869b089e3e22812c47d13ea3a7c3348c86971311f425c837f139619a41f8902d09c627443de842109961edc34d8681054a17b44ec44e183e602da160c903139e0b04270847d0972240c84183f109c61ef43c487b70cd22e244159024a11f150c9145025854a132c09d90bd06fe15cc4a38933016209f484790350b1240947f08440a11f132c78b816b204a110281ad0350391420e334847d09720fdc27187bd0f6e42f44158976a10306041084b898cd211f425c8fdb0f7a1edc85e8b89205a20ac4ca4b8992ee42044b744e1929611f425c83f109c61ef43db837f0cd240b44a882a50842132c2f690f10d350b0648184e1139e2e24265847d1d3e1ef47b6810702461edc334869b0cfa1a04160807505720a9474f87bd1eda041c46388c323be296c556827d21050b0616090ac97133a7c3de8f6d020e11f4091921d0f6e19a434d90bd0d0201d45b144e1939e491c26584211d3e1ef43db810708fa12e41bf83f709c219a434d8681054a17b403a8af2939f2e244e7890f217a2484840924f1231273e5c489cf24aa3c3443982f3060e423c32e847d097248f423e84b907ee3a7c3de87b70d361a6422785690b7a138492489b2990f1a04643508fa11e19ca92ad0bd0cd211f425c8fdb243a1ef45078ca18f6e20aa4e7c47d09720fdc74f8c790f721eec3de89d1024a1e443db8f6d09123c34439865d05f21a6c34c844f089615a4091807121b232844e752538ffe3f92752c5690cd21a625c4cea51712493e7868873060e4092847c68f0a32142c374908ea04b0a9415c922897133a945c490249d77102475d50258cea42f4334847d09723f6c3de87b7105612e423e8fdb0f7a1edc3dc81251dd619a44ca83f71f1e19a47cf844b0fd626342048e8705da38d25c4cea50cd23a7c81290bd0cea3a7c3de8f6d0f6e1eec2bf87b9024a3bac083847d07ee477c0b3869b14e6112c13e8fff1c6a10245c45083827602c405687ff249e19f40c3908304e9493e74f87bd0f6e493623e869aa04b1ef43db924e9d4b12e41bf92471e1a21cc1838ea5054a132c210847d1fb61ee479e867320ea194c2f68297204a2562752c873060e0be478684cb1d4917ce2f990aa9d4b12e423e8fdb0f761e443dc8eeb0ce641d432982a502760a5c05382ab1f9e126c7525247a2da49344a89247126a1ba415e925185520bba927c47d1055493625c847d1fb619a43de87b70f7615fc23e882b0cea45b40b38e470dd22c1a8ebc2c123ad492e2e3851ca06b40d404045ed89b61ba415e86ad1d6e48dc25985ed0bf20df2750c2171d420852924c071200542f616086e92179491e4ac90818cce4202920c2bd1ff547a620491e89207240c0a7924112c94916334924388fa3f6c3de87b71eda3e9a840c68108fa4202894c47d097244a2481c903248625921c7c36b071d490e481924196823a7c3de87b708fa1bdc33f8ae30cd21a6c3408f2d169148fe29e910a9d930bec7384ba180c2020a5c9c3f105f63b2427149038982240c48e8a11090a2e4c4ea86691742286491ec68122512e865d0891ca467150c3394ba1858219a424284c106fe3f6c90e87bd14161edc7b682a51f4e03d49194b93942219fc48e49038982240c4cb84850cd248fc5848b930dda2e8434087c1227e3d4415585dd053e2b340ea82ef1eb70a5412c82109727265c91f8b09020e3d6c5c982a5247948fe3348ec30ff23cf47ba922f974247d45665113a312444c2e94a3b8d5a108426d84cb096616d41be80b721fa182c22c9072920728ec23e84c11fb61eec3de857f0f6e3db4152890301ea3ec491c89910cd248bc91ec2b9099610841bf923b89b61a4c356923720e648c62598ecb246148e607a8f54a46f136c3568ee30531240e260847d1fb61ef43db89030cd23e04917c82b133d3e068fa894292070a9491786ed020e130423e8fdb054a1ef47b687b70f72049477592371f02132c09d80b1015a19a4210810708fa048c34d867d08961a04481890507ee01d43ff8fff16d6) (ReplayFast.packedGroup 6 0xb9e23b8fb084930e1c3e082490b7e03d426082e714da1a8c64482ed22da3cb4848899a9913130407a85bf14da1a84307837f0cea446472042e7870e09242df84e50cea39043e08249070e19d4272812f0c1e0dfc2eb8c890dda0b9c356909d0532058c07781e70b5a076c2e985050a66070c0e4803f23593226272924c94db322435a898f14da20443db906e961b1ab414c49519baa38fc30d8e30870f054c1c347078a7a16ac2e943878f82040421482490b7e183c260837f070e36143838285025e0ae44a88e930bae04b41e890e292a3183c3818e45227a48a473a8da10a6a3a2c2b6856f24891c1e07f80f504fa0a9438382ab057a387c8778b0d12a2266a383cf230e0e3a4c2eb884903ce08c47b847079c8a1c1c7338e1d052e08cc83a85431b413616176838699df182c8394387849216fc307837f070e390c7228e46870f1f04124860f0dda04b41738386886f427491b816300510e1e26d84cb084216fc307837f070e390421b84891eb20c1c79b44378c1e0dfc20e91d0870f132c21084290b7e183c1bf87031c8a10dc7168cef1baa35a41c38e31083a106419490291b0a087492250299f46136c0ae85431f2e41d481486e4a48b00ec29882ff2483192c39e8156a3a30fe471a515f8b5a174a895c5090ba544a60258102a1db1acc745424985b204f412450ad864201ec1b25083820e28827d1c5010a2219ca74fc0bb0781391642483149c73017403f4e1f8d4638e2707c99505f625da41fd21d17351f060a9883f0f820b6409e837f044a16fc7078e4505da139417482e50cd23a4c2eb8e6b1ac20a1411f82351b4a387c0f3853f04b246241084e459c1e493470782d9027a08943e0837f1c8a16fc3348e409c8b1bb48fa85d69c1f20fc33a48599092492241fc15305b204f411285bf10b220fc1bf87c11c1e399c70285bf1aba0dfc11a8e1d1c8a19a47494e459e52150429a88731d1610743118e829c7b376c72286191c7938e68e890229c1f132c21088491206174c33985ab0b523c2c22a84b290b30bb43e086ed107e0b6409e822505ce21626a6c181041d21661bf88590b7e388c6a68669046a08fc7208e0f1b0a373e329923290b3132c48185d30d562162481c53b0a7a110242cc8490ce6462478584590dc9212628185110ba520fe16c813d044a16fc3e0837f0552175c17582e91c851f0616c813d0c1e09260a982488bdb26147d1896c858311dc38b424992060b041128249107e17b4152824b08fa1f04490871705563c8c0ea890c907f11f425c85ed121e42f4490868107ee42b22f6c0f509724912124c91b04921a1412580f506fe43745048421099619a476187f9054a17b479e8a1520460aac87c89c08493274c48d80f5217a2854351868105720a94260848510b621643348e3904e61a6c50485b9100627043e4812d023601cc4d6827d109108961249083044920ee1f0915e900f0acc38b422584920b0411289028f830a9437482bd21d916ee3468e9889fb14fc78e422582161a1412584c1100e20ec41f90a713360acc7ba86a3103a207c77c87b70eca19a43e0869904a2095435a8481044a152c2e085bb09fa1f442bc819703420a1415d8dce92a3042c510480781ea042c3428d9684930b044818249100e3a7c23e84b901ea0dfc15283f71fb6313c3dc89511e7a108426585ed12b2408c155893521f3075479148078582092474f880684e709cc34d4807900e240a86cc09b016d201e33488070d0244a2403d0bd08fa12e407a880704fa24cc33483f71fb6313c3dc87bd132a3bac09287b70f12108408090d8900f42f423e84b901ea0fdc7ed8c4f0f721eec3de89951dd6049477c87b70f1210840808669128e201c49990d98ae61a6c34c89770cfa113c225856909121fac4c68fe521b2045403f4807825a0ae415290bd0cd2201c34d484981fe04040fc81f702d607740ed92412419201e2658421108e212433e844f0896061c3f5920d131a0dec0ed84d9096607dc3508806a00311f425c90009d3f11f407a8e9f0f7a3db47aa4f519ea2161c2c08f7a84930b04481824912a643e489552419e661a3c0c350f98cd20ae415290f924823d6c0ea8940a4831a8c34085dd0bfa44fc4c3844306da0f9454d50f985720a9407a82ef025a04c42608681107a210487c898f248212044b8894103aa47cc0fb86af0c7217343398f50a48319a435186810d361fec77c89410d6a07542dc81f68493240c853824905813d462448f59060e3dec34a831f031e17dc2b34249854a041c07a8f51057613042428669023e1c7c3ae8ef915a2075488b82950d42088c35a82490b7205940f9513d8a860a2a848d01b172d3d463408d968e2f1a043e042c192060b0438b924112363d448538a149ea31a8c2608109090a1a1433487c11d863d4489e82ab0ff2200c2ee87630f9227048a781d5046a424410852418e2e0b049208902a4ab132c913cf0d244d492629d8670a4834904853899b0d0a0acc3e084712212132c785843d0a8241d488b8940a4830a94125837f24921ba4920845f0bda132c8b68675249b19a47235249890a1a1492482b30f81492624282a50d0a0dfc71c8669172e3b0c265880302761f24826807516ce0aec86a8f0d10e647942a0923da0ea0a62548c72d152123f619283da8e2f0b0448188fd0e2e274a801c4cb0965))))) (q (q (q (ReplayFast.packedGroup 6 0x12ca37cc7730fe24052313c11f098e09b431392190fd647d437c8a8a8fd7131c90c86ad06fe1a4c16486e523ea1804305922d0fd6122c26384d7084235a4259837d004604bc75a462784da047c313828310260fe48fa8a478c1e0dfc2df85d72401204e40991f50d5a131c26b837f059a20fc84e8c2b2166195c37248138d5a0dfc15382cd107e204c3058eb7148e0fcc71482ad1515291e37c8aee90272d3440986690cea291a313c6ad098e135c1bf869305923cb437286e70bba2cdc1fc821f18560a7c17187730fe2189a59bcf2d0dce1ab434982c90dca131c26b837f166e30ae35682990b66182c0ef8417169a0df42598c11187e0b6c6154b379e5a1b9c356869305921b941bf82a70c16204c9164ae784b611ba409c4c709ae108424384b3025e204c7b4483f8dce206e16690a4902719d47d18e3300220df23aec4871ed11ae6245831d080e0d82136c11f242e047c90a811f166e1ae4263837f0cd248443ae8d9703aa20fc40982c504da0a5409d81f1045244a2409d21d160d09b605880ad0826075424584c709ae04f4162881323e6058c11484af096205f48f491f115ce19f4237881b04da032c107417d85ea05f23aec2a71b2d1ae61bf8f65115e03d4083914f0e3e1d7477c86690d713d962458d690842131c26b837f053e0a9c09786691e1a1af47d1830720ea19cc2ec84b30a32194c7b282e305ba08641558ad5087e16347ee8eb49ecb041c1bf87710f6e3db434c87f70ad201c4782837d01460a74155925c9d6b108426384d71e1a1af47d19027060e147483a865309660a740ef837c966f047c90b8b3696c70a847124b37823e2cdc75a8675242a19a490e82a116c639ac1f984f11cb13ad6334810706fe3f3c07a914f0e3e3be43ae86b989820a8435c925d048e1a841558f64966f047c14f82a7166d365e90e8aca966f041c93b866915aa041c93b8485155a0fcc03a87f70e3a1c7c27d8eeb024a3be4402905f0d3e15a45618fdd0b721ada49bc7911df224da523ce3509e2391a08fd25f023d1fae26386ad09ae108425982f721aa1f0c2458693059249bc3729237053216cc1be411f823e1fac7da84c7148d2b9e083848521061a6c07a880302761f24091807123e201241b04a478c1e122c08386ef09e60f74203903115ce291a08fcfb50fd649ec307848b020e1214263837f0dde13cc1ee8407166e047c07a88ae966f121427d8805246a291a573c0bb24e9291e59b86691fa51fae7da87eb243a041c59f868116761a8c26084850cd21a6c89f8273100617742dc87c924d6477c52347eb9f6a49ec3f54813858a204a3f5c10706fe1fac57388af01ea365a457d0d5098e04ec35e8f0d060e41d4339865323ca0a6a3f5c6692502041c1bf91ad01ea453c38e81251dd6420c22586810fd622bc75a8b48a50319a41ee87290dde0dfc8d680f507ca420c34088af1d6b3ad459b51ad891635a486a8421098e135c09d86bd1e1a0c1c7d190750ce61f0c74e84b30c9e46b27dad25f1f6949fe1418e469f9f131c9404fb59f6a49ec1bf84c10b7e022490e8fce9f6b49ec044921d020e12141bf84c10cd23f3c93f8b19167e01d43408fb4a4ff131c1bf927f16421a0484180f5250349f409d527f8b72041c24283f300ea048c38e84fb1dd60494402905f0d361a7c340856916923f7459b4fcf8cd2041c24284c71f9e048c8a7807501ea04ec58c927d890e43f47194fcf8e3a1c7c7758ef90d6a12743508fcf055647ca93dc2a7011149e63738f2ca4ef1a0490952758bc2448c3cf879d0e66208409f849d1a4942c6203831d091642c47825031a43a2cba19ac7b70f121a7c8188334a4e71dc4170505d8d264172516c4850d020ac45165271815a1ffa7e9c5bf1fa5485e10f82a1242e482a3ccc7990f3e3be43999221093a04fa75ad0d5090e35a418e85fd1d6a3af43ff80c71dae483434786bd1e1a0c1c3394fdd881620362fe86428e4720347ee87228e831b9c2fc840b0e8213ca937c693098e135c7f2831d080e1ffc279837b09661b441e952198dce3e32815c2f90cba35ca7e9c4c1020e121405d8fd3089609cc34d849d20561fe27e9c0bb06da130490c83c1093a3f4c3cc526d890a01d42b681230f961a62935c4130b1a190a778c0fb1de149a634982d30dc5499e299858ea4cb112c1df5263894e04ea90fd21f05b9498616e8c650ede12747b350b78dbe3efc37246f9855a041c12882dd0d0a041c37c8243046e42dc8a746f98d0a041c76186f92105497e8fa8088a4bb1304912525b858a085a128c685090a1db43b887630f6e3db41288ec3047a047a92cc79d0f4d495e28385190ce5494e1249249827a05528ecc5cd0a8607d28e8c0472279409e27f90269bab1ffc6ea51ada4a60df2895ce25223308fc6c34d419a82360470582391a95438e28285170ce542462b28194a0df14142868590a0af13fc89550298a0e143c2c8500988ee402237cc2350df1403603b892c9f63013c82b4e758a0214242c84e4180960a2a71fc76705660942516c69b0ff23bac79e8a2d1f9d38ee063806e9c67121c7b4901d0d7938c61a78c7b062138b67208dd90c3e38ea70ec6151c65375619087269b0b05740b081f0991308cc6c34a6d847e3622409d1e505291f068ec88128e0f1c1c29e84b30d62174a1c3c34d2019092633481530491) (ReplayFast.packedGroup 6 0x42c15681448adf058c0af827a8437086c2b78edc92d709244b55281833e46ea6eac6931ba949d69068f0ca4bf058c0b08294a4bb012c89e433786320f7c19b5259842a494e0338194a45b14f429d8f58a44b1e7c399813ea43f14f42ea52178d46127a851c5090ba91de67ab877909c610b41ee90a29de312ec23e813d044a16fc1fa84e3126e1eea514c4bf1de11d26034874884e71a043518a291fee0e141394f6f89763dba908c05d00513e963338fa48f831f0435b5065a0ca0eca835c3a320d548062828028a16f1a4c16990b69fe71ab47f951f9843e0b7a0edc1db053547c651382e2a3c7177467a4f679d3a0df2398cf670edd0c261c6902b0d6901461848c7b21fa454c02841418e6205023a0c7410bf2102c25284a707a611a436e506787be419a8eccf4f20b946b63ff827aa1e711f481f42e7897e0b9a859c2c50505429622e84b2a1070c0c89a833d1bab43546ea920ca0fb12642479220a07f12ec7ed50318ed61cfa80dc4bb1fef11f48794d979e5a365c37b4ff38bf641727e9c7eb0436248e49188049f9f03ec80d4fb5820e3bda7cac2a10cd20b743b887b71f1e48942498c649f1f111c7c74f8189821aec24c838c9ee717f43204f6989be3ee219ac56d09021edc19a844b1efd3d9616c8fb89d9f17e467a4ebd85f63af2313c36d0c4d3b16150920a9d7b11dc25e842c97732ee42594eb599d2326c0668d149cdf042c7d74e4f8d2a3fda37cc0bb06da1be2714c21914e9387e0f290d89c1f0a9c09d4d978de218dc67ac693059241ca186c53d061917b624085ec99df19f48f54c3f858a47ca2b9c36d0176189a124c2490ae6494a61ac181038930ae245840709e522be0f981f10b723e5237cc1451ff2189a2f6c42d0f4e15fc2cc87fb1fe515ce3348573023e17b437c47eb8ade1a6237cc7eb23ea485c4a14601a3ea24d22f6c6010ae617b408f84c72432104c45784c10cea0a8437c91e31cb20f944c648af898e17b490c86010ae6122c08f86750df222bc150925d186a389472581050506098c7f248af85560ac44a391e9096247ca37cc4c1053e0a9c8f189468c0319a426384210c02135c37c86ad096617b41bf88af025e0b345dcc6ad246e0a6459bc5b506f92bbe10f82e2915f131c21084d70d5a12cc245837f1e161af47d1830706fa19cc0518653059a0a7237cc6f90ae6047c3f5c7eb242e267a421c3e51d891be62b982a1023e15cc26084c70bda48643008413091635a41bf91e3131a211c1f28947054e22bc72c91fd025a409c14181d523b23dea300c6690bda101c394848b1ad243542108573023e180437c86ee90672ee40a246f989161be441985bf108649bc92e810b12a920ce37c82a1243d1be615582ad0df2485c4aa46f98d2633ba34fc3690965180608f8573098217b42638741091635a41bf82a123c6211c4a382a70df117b62b9811f0c0217b43f58977107e485c4b945ed9fbe20cc57785ed0d3d2bbe333898504da1e74410886f127e47d44ca45ed9fbe13042f6886f107e2bba2f6c81d104215fc3ce826d0bd92bbe4ca898d1c1e09b492c842c90673f7c41986690d3f130434f899105f610b43d08f3d10de291e7c0899e90df0ac48114833898e1d04205866907e63f7c26082a10cea43dc72c8799854e251a300c4c10ae6047c3008799242e25cc33482a123c620fc4bb4799823e21bc41986690f322622437c669023e21bc37383f3023e0a843cc893d054e3cb414191fc8f331204260879890df120426090f7131a1e6605d826d0f361e64227886e8c0315cc08f84c70c02485c4b987410fd625da300c4871ad215cc30088338cd21a7e10f83f30b7e15b431587ef0f6e120434f46018902130408f8601128643dc8fa899e8c0319a420584c70e8218041f982a109820dfc8f18947054e39647e78703025a393c1c58cf48c03120426086010cd220cc4cf82a11cde487c33e82ab19dd180633484c70e8213041bf8833108e251c15386011f9d20ce1588e1e90270a8435b47eb8562479a2b9c11f098215cc4b283f90b7e20cc4b0866701121fac4af80bb23ea40fc4b447eb898e15cc3f580890916101c40984f29067047c2b9896507f20224419895f06da02ec8fa8969200e178476748338ae61fac04484070e52204e8fa86ee8fd7047c2b9896512b615b4044848123f247d44b44573823e130441984c7027a0dfc2b9848b2432104c4b486810d461fac4b0866701120a9c0ea881312be02ec1f2903312920b1414a82290cea349c41a85b903ee02b405880cb02fa01748f848358cce11dc1394813898e48644b491e90bfa3af425880b923e640cc16289488fd7047c2638573243225a43518833106a0dfc04482a703aa1be44af80bb206625241628f5123e61abc8d68673025a476237cc601115d0e4e35a8f730725189e1f283c08ae7047c260895b09020fcc41f89690d021a8c04481d50c4e258417d8667085a1e843d3857f1e7a16643fd90231eea1b142b982ab1292177484089268c4f047c04482a7107e25a4340895b090220cc41a837f1f9e19a4300895f04da21bc3cd460181fe040420585fd2276031c060920c84db0fcc1b6907c823f09b431383f9023e47d41418a46823f047c313821f07f209b435684c709ae0dfc34982c91e5a1b942ee86010c161be4171829f0532077c278837d1822)) (q (ReplayFast.packedGroup 6 0x323e03a8a58984f109c212823091fb0dcc47e4b0788fe3dba581caeb07fe267257fc1251dd602ec0a28143089a405a57cc10702892bce23f903e95d712ec2734ae9897611fc85c456f8d260b4c2b791d89477161c51d4a73808e387a51dc5810a3925663dd8ef912b1288e1bb80a492b312ec910494f88464222463c2a1026639aa461c2b105b920c607a8e0e905f137c0aa469d820e453a33fc4bb207e331c35d45f5843e0ffc4d184ce8b970a8473545b586e642941ed42e7827a137c0598154844b101417482f50cf504fe2c6835e816720bc05984df05b204f409f860f044a0b9c853898285d3108426c8373080a17d42e542e788fa02cc174903f0f72133415282e7084216d44a391810cd2251c25d847d207e1eec77c86b50b720a9409691268b6b1a842da898d0c0313647e145b587da02ec0928eeb093a126482942e788fa40fc3dd857f132a0b9c07a9181128d0ba6853813e816716d426f82d9027a04fc307822501660ba433f8afc85d3041c23e903f0f7a19fc94786690f6e3db434e8831160e0c0c57940b38b6a041c26f82d9027a04fc307822508fa02cc947869d1ede2df45a980f5249d02ce083847d207e1ef47b680b305d20bac09981231bb6036467940b38b6a04fc083847d207e1ef47b691df0f6e133446180f5027602bc059894f118e44d434e8600929f133409d80b32302041c23e827d03023ea494448c7a51e29ca461c47d1edd20c623e869d02461a6457980710ad2103c1b145b58b6a04fc374847d0bf60b0c85586e108b21a34350883105de0a7c5114831a2da3dbc3f5c0f5213516d685e813f827e16d43f5899f105f1a0464747eb89be0b6409e85b5044a04fc23e903f0f7a1edc91a847d0976041c5c2928f0cd2490c34e8b9b01ea44d45b547bf86e6100494d469d87f601d47f145b5827e11f426f85b507fe133c3dc87bb0f7a3cf477c87b709761bb434e86691fb242644ac469d897611f41ff84cf0f7a1edc3dd8ef90f723cf480286690fd624cc15290cc8ccb02ec82745b5827e0b6423e84df097640fc3dc87bb0f7a3cf42bf8ef90f6e1e241ff86650cfe19a40b3924321323f4458380f515e6132c152813b226a029c2da4665897604fc26f86ed07fe041c2de847d207e1ef47b687890f6e1eec77c857f0f723cf416c866902ce490c84c8fd101ea1a7426582a5057204ec0538ef10cca1a5c5a9469d8cea29cc13e8e468d2f3c3443985412451199615284cb01ea04ec89a9181016602bc30086810d361974122824308820c2c1d18f1d1b19180615c8a5b118e230c13e9085030219f434e45bba26a287c07a91208b6b3bc457e44379cb61acc74142b5818243c20c3c18f042d04fe23e86ad207e1ee43de8eeb024a1edc0c3813f0cd23f644aa905d0bba182c4c483ed0176199488c42798efa1f4a09fc18708fa40fc3de87b70cd204fc13c8fd90c0109e681e8421057a0a94265923a827f11f435682bd207e1ef43db87b9024a1eec0c386690d2e0ffc77c8eeb09760a9426d86bf05b2133481e842104f212cc1b583731fb220c4417894f01760f0c1e082b5027d0e7e4399034830f11f481f87bd1eda1edc3dd857f054a1ab415e8299213a0b6426f813d020e477c1cf86691d861a5c2da8225119e298c57c86930452061c0b38fa716f203d421084cb027610dc91b80b1147516d6334839f020e11f481f87bd1eda1e243db82a5057a427416c84df07fe3f4457584cb0b6a2ba477887bf014e177409d85bb20e52ba67618ae91f4e122407a8f0d0ca6426a2dacaeb08420af415284cb246e1ab414c84db096616d41be847d207e1ef43db83ff0d2e041c7b6905d23aa345a575c47d0d5a0af481f87bd0f6e1a5c7b682a5053219d47d386990ad2309a3dfc47d207e1efc3f887bb1df212ec16c84df0b7e3bc480a86b5093a3d2234bc2ed0d3619f436f439f88fa40fc3de87b70f72049477586ad09b61334951928f0cd23b0c1cf8b03084212cc1b98aff07da3ffc225869a873f1334083847d207e1ef47b687890f6e1eec77c87b9024a3bac25d86ad054a136c1ff8fd1073e1084259837315d602ec8208fff027f04fc225869695d71edc7618f6d15d6458c7d3439f899a45b433a8fa70d3203d42b4839f02751a5e24e8696a5470a9415e8f2d05da40f413cd09d04561ab482e8693099a0a643e184db084248dc25982f703fe09e422d8115241a426a81ec2d9207944661f69040a09302ec824503da3ea1e8a68bc3c9207a345a716c47d207e1ef43db922a984f38b4712919522310e7e61384b3073e38b281ec12301a637427e8c0752079199622683c48cbf04ec2efc0f51edd0ad605d84bb08fa0ffc26787bd0f6e1eec77c87b9024a1134227810b07820f1424d849906e2177c7e88697056a197c3328ef30ed14a8626680b50ba207e42a283b89f5301c409146979f521a5a866c2bf21994a7e26c85f51ef94a7607d90128b97172c34f4f7d8a3a0da47be529b899a0c0c89a812d07654a6609f9041092604943dc8edaa2cb1cbc775879d0f72459294bc22901e54a560c09288a52705e42ee8212a5230c8c237528f896e03ec3359242a51b14f40e8525b8302496a945c24912754a260e381c10b123c72943c76b0e8d407621e901d1eb94a161248a60a0ef0b1475f4775a0ee1dd2781c04b1e054a0e0ea820e9dbb) (ReplayFast.packedGroup 6 0x28a255cc983020e131c46c88d7054219a47ca8ef705560ab45be8afd1eba1c7c7b68ef90ee21adc17185b9043e2ae45c282a703aa07cc8478f509ebb131c46c88d723be33348a78ef714ce2d4c07a8b7d0916435421e8f5d21360c1c83a868f0ca605444ff8f9505560a740c081df23593f2e0848fca904b0ac4364472f8e662094397879d017640e27e6c48b080e42ec8384faf85621b243ea4b11888a048a587c10d08dd2c2618c83eb07892b8e23e86810932123c86841118222402a54fc4c508060eca072c21901c92a2e1f5904693ab3f3454f40e381c6139a4aac1071f5d16c65878283151625542d88b0902a227540838b0f15c60a8415391f523fa2c446e680d710670ac441988c28b632c3c57182a109be2a2c15391f50de6389a1bec5b106f949ce7b69272961f053c4ea815316120b9c587523d8a8648f2138c16302be09c2852c52521494b1635682cf053149262a785a32491073e07483bb1dda13e40e752c382fe46742bb52c18562041c37c52bf85ce092295ec5330ba516d626c84cd0b6944de16b80c90dca12c489b83da999312fc3338cc8a577309c74c865909653f267e48fdaa01319ac80451918cd23e9a39cc59f2322024439c52b982c6058414e449589a21a140858fd90ff204943d684951d3d2ca659489e504922d1a95bc21d16514ad690d8088a55b19a495652b38cd219bc50652b189b61b4474e912b096547368e6889c9e133c240554f679ece12ca851c4ff21454abe334866f16794ab633788f2a557057c0b08212973319a43378b98a463136c3689230a2573b2c1e4837ca1db1a047cf4d4ba1da3a3a3eccd4b0fb244aa6bbc2411aed382e11b8c889b03360411d8e0aa1130fbc84451c3836a470a954c02d0a460cc421582ff04f215ea8c8c52d23214a9e2f083ef0d4640543f6923b824a3cf4790844b0d8946e61568f94a06f40dc28e500d836e020a7eac68114493d2607681029c2b2a5c3724d93898631ec7194903920611047ae83af09123f826becd7d00e63d226bed00d12dd35e62cf91b89aaf0e1419782fc9a8f116c132806c9a87156c0364d3986ba3f52036c06d032a01ac2374d3586aa48ea698cd311c2a350c12082331a8d34c66988d351b2608f46bc4d35846a090c6be4d319a6234d411b8d389a8738546a1823b1aad3856122823f04723852952c61523794a8e30991bca537099c5f252898e1e1d3a927c7470ea249260bf800503a544e616b860b019244e291dc5370b293e2624584f2999b120c7c4442f999a10ba71fc0fb199a059a70bc68b1c7d35fe0cd81a51b59352670b8d491a7608d46bf4d49847e08cc6a44e179b2a356411c8e16a44b32fc1988e52a43f009400b80b6a403008c00a80b6a39315047f051838c32187c748501b8022406a8b8d0570f01406e04f87c6935f26bc2df89aa98db11f46364ffb82ee0a2c29c83649f7b19a480d40e3a2e2038a661ccc30eb93ade1678ffb1d6e11b47de516d83963c7c789516582ba48041455163a2c6380430b8dfaa2c7186c30c8e7ca2a31df43a1512187da2baa88cc2cf1c231ab426d8bb8888f111c226833a80a312240284c899c223224712510589ba253a1e1c1251e7a0f0a878c6671459435e0208174a167069c8c850ab80c206bc04250a79ade360c0d08d649a6734cc11e8d86a00b0aec85942558d1609527ffc4b907ee139a33cc421084a19e270cc6930dc90f0e1e283c308963862366c3ed21121ee48028ffe878f05140a1844d089e126c24e83c71f161b32852c33105f913f60f384fc9a97352c6a782411a65268e10f89a321ad230e15088c29f373e6c8bc444985621122809c66f2025112679e8eeb089142260928eeb2091421639791650f3a110c1e24fff89ce133c2478ffe9a2f0ac41f68aff0f72345a839d16d0505417e2399104885f11d42174ee786523b9a7d3c4851f4d3bd601a8ef4a0a70fac8a84f7788ee3dda827c3eb20bd1e1e1ef8786a083487c1d9500ba0161b8a81ec6470742190281ac4bb08fe1ef47b687bb1df21ad435d82431ea93fe67d087bb0afe059a68bc0bb07da345c2678493091e110c0a18ff91d3d405e8e482969fff111c7ff50058926139a7ffc0bb244a0f0a7f1c60b0bbd3f0e4048fc28893050c0a2849d08913ea61fd91829a2f0fb42738aff0f712c0e15391808d9702d42e781d5054e07da32fc4cd02760e8c21e45df859a41ca1cec39d0bbe0b9c8fa8944873b177c09e84df02aa0a9415e903d08fe133432f86ad099a136c21084b306e612ec7d087b9024a3bac08382e7025a02d41ce843d08b241cc2ee91191581177e26f85df05b24922364ceeb1e7a1b24365849d1b551f9616289568ccb0b9c4d045df8bbe199417389668ccb177c68b86648f8f07dc1e881f08f7f0aec87c466585ce3ea407a86650fca264a332c2a505ce26741ff89a109be1bb458187b91dd6049479e86650f8e262c4ab87bf219a25d44988597010e01dc2b88cd09f530a947d44d178bbe345a7e1c7b909cd345e1738fc3025a0a9468b89449f870a941738fa9a30225127b7c0ef22513d2603a8a529a2706140e345df88fe177c6894ef185ee0bcc1dc4d13827a137c0aa82a52302344c3d14d8d8d461aea689c13d09be0554152810705ce44d48c0847f207e1ef47b6812300ea2aaa66eccdd01b2344a68bc5cf224d))) (q (q (ReplayFast.packedGroup 6 0x35923eec199033a374a3d7d169132e0fe44be44558a5a465a139c9e10cce279a072c5031fd102ce16b860b0192044489b86cf1c29009e0138273027a039441c8517004a141400f815308aa21a406580b3108223fc083868101762a6445a85bb0ce219a468c82ed1a5d115613980e50166054c1398d8701c904761f5811c804f09cc09e80e51072145c0128505003e115401388a7114228a435686711146199c12480cb113e02ec69786ef0822349c09f83eb1139009e22a827301ca009c12488c910d223fc268c2b11f29009e22a827301ca092413988a10d5a0394514802704e60394416888d21e221e2013c2a7002e009c334810323022364516883688ab0394173827388aa053c413827308aa039442084851072229c3ee88970d0a13443d788e71f3e1fe479e917911fe47d443e47af85e6132c22091050cba1ab47ec8f9b11fd1346420889702121a1424284d105e6145c28280f50ce643744738d4f050619a445a8f85184a1eba3eec0e504e6209c42088a708aa145c2828ffd10a219cc09786690fba1bc42e5485185e6145c282885109964502428cfcf11cd20ee333913e904f054422a44b58f36207c1f4427388aa053c22a80e5107212d4139882711621a0425d847d1ad2122444e8fc12309209e13980e51072132c88286a108fa0fb44ac84ce84e709cc072868110720fb47de427384e612d445888f501ca20e441383c107da313c07a8b031119209e25b91050d42039423e88391aee20ea139c4b5094e1334413883901ca11f4428883b0f723cf42539023055647cc139887890a3133425382cb23e621d2413c8d91072039423e883b0f7a1edc8888fd91136223416391f2896b1ab488284cb01ca1ab488284b508fa3f6c26f87bd0f6e453c8f5867d1f3e21e222ac8511072039442d8827097611f41f684e30f7a1edc42b82f7084635a4265845509661ab491a886490af31e442b48519452054c42880e510ae199c25f88a10d5a21943408f9f0ff63be47a15055816a1752397c3ef0e5d3c861f084b9088a112c27190551e41421625c836d22fe48ec36287b9088a138a484c6310c5e34140678dfa91330a8c89348698d5a136c17b842321252116111825281cb21140a980e4908b039442288ad11421a8451488e311e50396422883911f60fb4842886101ca02e47fe88990596053423684bb1db61ee479e814f115a47ac8bc890881cb42144308839108a23ec1f69123059612ec76d87b90f8a3cf438c916b121203940a788ac81cb45e444c916d10d201cc072516d8302491c44251238bba12ec76d87b9024a448c46a84cd220a1ab41e18908a10b20e4012801f027a032c42288fb210a177409e916d02a9421608380bb07da421494c516d857608540ea8884a2d747d4442514f8d5a0b3c28b802703aa42dc118829ca29b199c47351118cce23d2879c66711d9438e10f82e09a9f122486d413f85e6005c17a801f091604fc2098d4ea1a3216c6c3c249119135de91187ba9a9f01fc1b04d338cce228a5c9c6bd222235ca514c4871ad104fe17982f50916104c09f48e588e62e4a46ecd4f22d608ec6994855991235dc6c045998b320cda41cc83911ca215446dc6ad1143135c263894e9073361c45088390d46237446d88e388f20a8451448dd85e621548718d7290ab21544728d87114220e446e847f207e1eec77c86a309764884471485590aa238c46e88390d5a4414265928f11b5215647188dd05ce21523f4c6a30fd109ce33384bb08fa09ca6c3c15311ba43444714d4fa2d6353c11c8d86a1af06f486b50d18166053c42a44ab895e12ac23745eb854a0a522f4c5e909f217aa860c4c509e542962e6924a8073148c1988038a12b06e489e4f57819e347a575cf5715d5424663b819f1acd3dfe02080849a4b152c8b64a27944e3332400c075090649cc091417d86ce0d8c182817c87d30c641f485e1229a3492223c0750ada0ff47bf8801100616643e48446885f01d4217505395a6092455a469d81ea1a723a0c6e70e811d9e115827484ab042c3b382548fab0abc40487d4878f0fbc1e34d2382a602221e3c2b10bc21cbc05d83c68f2b401c1b685e10f2a4a9c41080cf1a45125e8298451092e425254cc0bb07d60c640838a991999423e1ad841c886312fc21850719922320c0cc8c749e5f3cbc10a504f8062429281ccdaf034e369a218c4750861402e01f8102885f03ec2174f5388fe04247a94fe595aa2b0c174c4c905d13ede204907087cf3f941f38fb69fcb2a9c1f08aa0870f0e8c1c34f5d8a6e3f8278dc46f04ce4242776c54b0af246747764eab8f66179a073c03d1c7100e601c80e69c9f14e478d4e4980be01fa5c2c34f01012bf602483111e1a074255cc54b25852756021907e91af3e8c2ec47238652020238fc107090a15b41fe80750e46333234fce491c99111e2238ccc84a3042412843c193060b6434f8b83078243ca34fc1510cd227fc0838ab916a60a849368ccd170a1c7438f84fb1dd6049477c8805209e1adc34c8b750b7215a47ee43c18f7a3db43c487b7251e2df41e084cb16a601d41fd8ccd13aa3e3a1e0c7bd1eda1edc24283c101ea43021e0c7bd0f6e137c78688730cba15047618eab15fa19f422581550996122421087b9024a236446b84dd02260b447278fe5029a2dd405c83ed07820dac34f4f5188f2) (ReplayFast.packedGroup 6 0x44843dc83c30d863ef45bd4f3b8d460a8479d4f47855e0ac457a918b13f13cee7ea8b7a9e7311fc7a3903e976f2edc79d492d925a24a240ec1f903e248b48af476581460a4235dc6a30d16042c1598f39103a207c77c87650d6a44b435d43098bc21a8c26085bf06da48ec3c7880b0611408605184b29c2b454c70a913d244d406e2628600a017490442b46fb82c2058c37d5003808e05d27f4c16302ba34c27e4c47f1f91253e01384d9129d3f5e22b84590acd3f462f882109b1336248458cb49f830bd417b83d3004d3eae0dd91ca87e306fc32043e787ce2af455783f1154517c62fe80270be13e1628c868f1f0a00a27cdc22d04f53e16116865a9eb703a48dd4f4588fa138a79fcf41199d374e06f80d319b9360e2a283a12311349630386910bbd29f603a89a88e030a54380829894cf299c2df8a7c907320e46924a6387fe0fdc531492d92560bec49646db89621b6c1ed45299ba606946c142278a52089a799c6ad05393c7e25f86a30d02199c7eb8f9e9e3b3eac8114f1182260b448314ee7a3e2048a549c4830f123db45494ebd859e42726d5c6112379364e295803505f9107e308841e98db149c0d48e96988f13243004c098d4640ca603c26108dd301601390a10c19300e2388a791803440c884847308f226625fec6a90d563d3c87a4bfba45a174a5fcc6751cd520a613e882897ef121c53c4bf58cd219bc5824be9841636e25f1c04b02e92f8682085d697b336ac8104bd18596418a5e3c34f20852efe30a859d0716170a5ddcbe1034e30b25d3cba7034e06945dd4ba7974e06ac5f14bad8d66311a52fc1a1234119de0e187dd087d0c363189188847b153c78941ed89e21bc20b7c5a3236a18642a387510ed6179209cc30d17b204e486b830d17b204e40208bf5095a10942108427094630040b78bfd03da2efc33b8c0717f23c7c0dc8bd107a210ac60183b90716297c0d0823d17d22fdc12c82308cef109421086768faf01040dc807e83db04cc5e3416f861a2f645e38545180a10841868bd91e2a04e41a78fb1178e12b425183b703da3b3209cc30d17b22f1c5fc8bad17ea04e40dd816f17f504e65d68bf5180204e45fd42798c961f843eb84f50af104e65fa8bad03560c345ec8bc717f2011c0f58ee702de439c09c8f1d221e3b340d68c0317a2147c6038bfd17d2187c01c854b04f215e2602c04703d63c725e3c427084a12bc14d82310532095c5fc4a6f837605d2283c421084e040a186c421084e0c34283900b17a1141e5fc830d0a0e2f1c1228c07006e29bc6008f1102ca2fd460481a7007a3ccc39a80e923422fa40d98bb08a0f0914603803714de3004293830d1e222fe40b2845d08a601742838bf5034e3ccc39f87b5181200f42118721201e057c194916717d246cc7c28a7b180a183c79f91248a0f0c341228c07006e10840219069065229bc600852717ea069c799873f0a0e1ed45f491b31d7930266c981f497ff010c946450794de30042a5819d061a010c39f87b50e6a03a4788816508422fd48d58bc70a0e0c4c194834f14f6188c5ff45078a0e14f421181f494f7149c0ce854b0af129be5378bd11dbe09146034a6f9e3e0c322c9c329010d0c365fa8bad1e8a2eb418680d3178d0c365d68a7b061a30042c9863506523d6c1e5841a8b272eb453d830d18020ca401781a51e661cd40748bf9180a4a045f480d3036a156c5e3859314de18546014a7b975a29ec5fdc0d9177d29ee5d681a5005e3ccc0698bc70e6a03a47ad8bf91f3630047c28fc114de29d631a912494df30041ee8bad005e0694799873501d23d6c5fc84af084230149408be9181206d403391c30c7e29bc12f905d14ea29f453d84b717f61b0c6364fc18c1e449460292810c2a2fa46048c03036a47127cdc1a5005e3ccc0698bc70e7e1ed439a80e90a4e46cc602820b02b22fa2186cf1102ca3b9c18681f49eb73d6c5d64f8586fe0e8c3028bfc9eb72fd479f8f448b2714cc31d85929e8b037c5ff4f3f89e23022186c42106520cc45fe83a106193cce74b852f0a4e301c76f8c009dcf10847734f1f8842109c8054edf884a108476f4f1188423c4433a8c069e2310843d8c66f0f613b9e194833106662ff48358bfe9d7b082c6024423807a108c213809924213a8626683b69cf313241db4e178a9e46bc94385e69c2b3c5c92e8f589c1732245964daf88f23c426c9c53b0cf12d3e1fd83ff169d361e21090029b0313348324c8987822e1a42ac8551b02322242ace0b10a935de04c813a9aaf0ca483f4d4f9e3e13a2148c2910965073634781cc9a8f0cb430247f79f1e1fda693c4bb08fa3cfc6cd4d198cce3af263cc46d1a8d313e04c901a8c0b00ec302411d89060472612c4871b25265e2958d5691cb12e447248578a62215a326c1e70c99256602090aa91ff193c7a243cf895a0f3a47ac0412129239e0f791728147028c59b48d99cf2009a45ac4811fa11de623987789143122c937489ba5563a8244bc2711e650896264822490eb0b147ad486986fe3b9a432c10b1c2d216e261927c90af00ec18048518d8a3e2c5844841899a132c0e846058a6218140ab4839800a000c8e38e96906f01242ed83af226241fa416c52d1d2d209e0cf90708347068c6418da7035636ba0d1c1a3033e068465641a39922068c6e947dd904e1f748534827a072)) (q (ReplayFast.packedGroup 6 0x398441c8d949c53065c61c8c3d0e0e3cdc729816b0a76385e6ca81f11cd649145dcc12d085635624b5c2010406347c734861512d528be6e185b909d207cc3a681ad037606e43a28db91cc2056465f496b840607ec3a3ce691b72167470b46ff8d5a2ee22a9c96b12250f9e16c911085df154c17786ff029e28bc8c582c70496183c0cb81811b7238a41f383290b1a39842a58f130e8e1ed453d85791b2a14947668e5287cf10541f38e5a9c53497c17a904103aa491c35785f70be242948914a2f8512389a37fc6ff05dd1c0619484148dff053c888455385de154c8c5910e8aa70bbc859910f059603240ea86ff0e01016e2a9805b02fd24be52f8db88ed300b45ac8f2711851d5616e88250ed90bbe1778155103637ac15d8a2f1c9a1d5449790cd218629dc3b480731b7232fc0c6825923ba01fc7d98c15807a04ea497d12d056644c23aacdeb13f6246c3aa90cd142626b4497921d0ed201cc5048db9197e43540c6807e8eab206c50a891b145e0b646f5860f1426121414281970eaa27024f7c07513dd1d560ea82211b861d4c3348755227d29566f58d1f019e034c67c8cbf007a06cc8f2820e85df0bbc0aa4a119c522d0410e8a4885df42cc0ea91f50576445c17785eb0d42295405c8a11182a433489890332259305685981d5057617ac1778deb182a09648958a76982b42cc0ea82bb05de17ac52a91170d5e450c6f58e99027602c471c8cbf182a44947b0c0df1cb530560ea8f6109fe415c14581f2942342cc0ea82bb22860bbc6f58a11043a43d487289ad19f2399c272812d1c8a240a52acdeb1b86347c10a820f184209643a68efd14aa30548e181b3035a398465f8c6d1b29295603080d3197d24be4978087197e01cc52a513799f2411465f512382d607ca497c087125e448c65f510f8832396c8878b7f07ca2e2a887c4191cb60fe48874a7d820e092493b8c8892d725ac4ba492792b601dc493490b94fa244c03b890a94fb01cc53e4a77a50a29da898cb8304922e8a896caf704922c2a895c7691b71449e0d38d948ed306840cc819f1cc21da46ca4a5580ea2952891c07712e144864ae824912cd441e07d8479220d430e861897ca2230a0c71350b38bae42cc733510f88322dc41f78e5a969b2d3420b8e5aa21313046c65105a56e290a881c5bf13b943d606e80cf01b2396c68f8cbf083a44941ad8e690c323982872ca110b7e27ea86fc2011c993c6678c91b4a1bb25f448d90c384922662859cacd0b7e2aca3bdc5030ef52c269168b08a1571a8c7a84d6b833e35aa650c6a30eba330c32e8ca11021290603a807314813d1e223844f24d92c961b490aa87c70a8c846430987c60c22428cfcb103d12d62b6848107fa1a0442884b506320fa43c480d30675248e0bc8b24921f0c547a347ed8796083a3b4d0d7197d1a9e2b491fe8d4b015c341c54f02fe4a1c2f242b78d4e1a9415b86830d321adc3b485211de50cd61fe83348f8338b448743e98ada0fa234dc1851fa105f6111911e80fb162c206807d02f917b6333856d07fa17b417c83b10b721f02314c9230d350fa62f086290fda049479e83e8a157437c14c50a780ea01dc499508587c2421212ac2b304a940262a785e69b5712b48044d939f8244ea63cc5211b550dc62308c7885eb0bd41b84c6d805e31b24cbc38b1b2500c60188996a143149c859438780920e1a1e7c4a9079d22d61fe88b48ef312dc3bc5009894a44aa46bc53b11ad3cbe07d9008883f151c20f47258d2a1c920c3c5f1030e3cba2b2c5651fa1425647f835e8e4b11a43478724a1270ddc7be4c67819e319a845d207240a187c7304b939d9a2e4a7a5c68d1e9517be1d58d7286f33cb49188cf483bb17bc0ee8378a08f136434a92909f3b0db482343718a0a145c1b84aeb85ea0bdc5754bfd97fa3e72815d02b24113f0e1fb8fc29e5f17c47974f6183aa3d82632c10718c9411e1ef9046a0ff3e642d84bb7855e2eda714c21f1c513d7e32e8f5e9d5f3abc79d503786d240da515ca2505ba113c2228a2aa0d7057c0b0820e96133cd42ea46278bfa410a1b8c5f105ee430c013422787d60c648238b090c4e0dc411350698abe3b4a821c4030cf5410616590e483b7076c3ff478b8dce1e2a81cc5d123493d8692c9246952f2a5c7b046e38dee1b8a54bc2cf152d0e9e1cc83a709653d3e0f9900303ed3d1e0f991d103ed3bee77d903e9e77182c0138f4e96fb041c9094b7b8c8613c43204339867211648604b79a01639c22cdc59b0f190de61bc85b69503112c5404b778b7e1aea3cac68107f216fc35184c10f292dbe6748cdf01ae3412428c5e110a1178e25384b10765089e2f18226964b17749234af5848620aa575c3db004d2ac67168ac893f32bac40a497b8b9207640fb4775874607e2361c0c904291246157847f05ba124479243c39d6e4b12093c3c316ee049c592814f0d85124624887748d871b0c4fc466d9be60cc464d43c392f619b40a98b24824f0f0c093497b82a227e2361c2e716f519b64bd8b7b0d8619b45bc46c385ce2ddc41f921516f919b610f8955024f2df416686ad23e62ac2016c10705621a8c46186630cda1db43b78771144a319477588251df23db42228689024e04a457c8d8d02463d542ce8055005a00321e1cf3b05560abc1588f4715ea27e45b78113029a02e40a88b7707da) (q (ReplayFast.packedGroup 6 0x1cd40749281008b07f46dc4009997e003c26f816f00122e2420e4009801e02346ca8deb034a399c22a816f07ba1cd43d983bb01d2137c61b8c3b1eba394c0048605248a12e41c0854d0f72107420a860f0c6a0ef473492811b72072c6e191b5012e485c2f44009811a3d74729800f1b2a00bc6f581a51cce11540b7873f02da1cec38d8735077614b426f81ef1b8607cc2cf8d791a3e026405b841d008a183c31a8d590b8639a417d91b5001201d407e41ef9bd6069422a873501d2003c26f841d0c6a39a49408db90397034c0e5416f9ec237aa047c611236102360468e53011e33e40f7834f05dd056e0cb828a811b023c0f78329011a33e46f5808b1cce0c6c1ad8e610a4a0f7401a82f1001e137c1f38dc302b602440da84b9019e347c1958e690c32168c2a391b502de1d3437e8f071de615d417f86870cc23fda1f3c04109f90c6e6f58cf901ba396a045c329011614ac4cb864b01ba06d406787e11cb6024468f831b1b8500ae734802b1b8502360f78cf9011e0ca400784df1b2a14c40468e671bd6037472d835b1cc242840d3873f0f6a033c1c1d1b31a3e39a4195c631224906d601a81b4811b00d4194808b132e192c3c187e10e1a02ac048808d1b86347c18d82ef85de396a18dc35b040a398463c8e6882570814734408f99f237ac0f7808f1ca6010c06780a9a01e347a047c1ef1bd633e4054808e81d71f5c71340a98082033c68f805d0106024e0dc8e26811f0f9c307831b19f237ac00784df1b2a14c41c487350e7a1cfc77e83bb0f663c3c32587b501ba396c31d8631082a398473483bd034e151c8d98577065611ec0678d1f186e30ec7d487b90f7a0b9c04784b9070602a48da8dc3040239342f486810d82114424f80eb0255023e01a8c37187602ac42b808f012612dc24f85a10bcd0e266ca81572142065c0cc8e611b7214cc2ad8594863733e40f783891cb60f9c18d8deb001e137c20a8f5707e3010402e9157037a020a18dc3e7071233e40f78071001e07e4733838b1bd62a8423d860f1cb614ac26f8415019e3ea41de8d1f0f7a0f2c8ab87891cd215a42ce8bbf06761f6c18d8eaa87cf0e2472d800f09be1072149c55505250e2667c82ef81ba37aa149c1bd087507be6f58cf901b232fa0e5c1fd1a3d06d678482fc8233396c7338649070a04620b8c53d1fc104667ae8e5281170e241c58e5b00630d3c729402b840a347a007c2ef098e003c0158f8d010e32fc0188deb087e06940d58d951c4e39847d58f03027500c641f84c71f1a021c65f81d51bd6370c01885cd011606946ca88e71c8204ea045c08b0e6a036406f8cf91cb607bc31d8d9518da3982045c0e9077630840e58e9b1a3e001427c85a302fe01a65f48e688063370c6f584c71f1a021c65f860f1cce07dc0f984e90b3e02b478b874d0ea20eec7298f0702da1d4c29580310b86396c2058171010e32fc61c8c3d01a6088468f8151025a13b448580cb1ab2216c03480651afa24b423782fb023219f49098a5a805700ac0a992b51bd500ae2638c39187a07546f5802b1e6a022c19492bd1e6e06d4730853f224d06d661c8c3d0e0e3cdc729853b0a7e385a045c02b1bd6021c65f808b034a067c0d58d951b72398429f8f78811700ac0ea8087098e30e461e8f35257a1c1c79b8e611ca614ec29f92251cd635cc0f88bb914a500ae6f581d51b8647d42638e6703ee07cc27480b10e9a1d14783802b0916054c0a884f3011606d465f8e3900fe0d6c68f8061125e39820dac1d51bd605c60d58f4f1cc1022e53389af011644142df8a4a8117087c15886a31c9a3c9416285b08057021c78b8cbf1ca600c472d802b033e06ac6dc8e610ab610ea015c087197e2d340698d1f025a0f2c42d8e69125a185452b400f85de1fb40a981b501120bbc3f681b502a2065c2638c39187a003c79a802b1b8617642c4853d0a7e42fc7298d9521d21cd41dd8c210d8e072c68f8cf9011641ea015c4c7187230f479a802b098e30e461e8f350bb2162429d90bf014612cc1498f70805714fc2ec400f85de05443f681b51bd620fc2638f8d0c1e065c733817107ce389c0078d951e2e06e40d681bb1ca632fc6dc8e610a56015c9128ab9127229f44dc400f832e183c0b881df1cce0fc467c91e5208a003c0158049197e20b4729873d0c9600c472d8a550816032a1f8cdeb019e347c06c820507e232fa0b8ce671bd6370c274874d1dfa13dc6ca8f171ca605c467c9045008e32fc05b80d30132347a27bc73908aa44da1f3cc39187a1d941de896a836b37ac307819703aa370c0da82210eae1d4c77e83bb0d8e13a40e58e9b19f2399c00184f703de3a5c6ca41b583aa05441f3925f1c4e47cc51786af1cce17347e885f1030606d40d68ebf217e468c0f843e7858a0f9a3f6c2ef02a620e40cb84c7187230f404481d523ea370c6f58f131c52399c0f984e907761d4c11086150c42422c7348e5b036215543f68ed29e2707542638f131cce38a661c8c3d1e6a370c0cb8e290e0e3cdc95e83291ca605ac7308d9503e2489487480b1201e020403087351a3e073c6dc4f139bd6370c0cb85b909d207cc1dd87530442187c30a8e611cd206f41069148907305446f583e704963cb416281811c4e20e410f8ad3138629f44a148399b72065c0ea91f3145e491c6e186b11cce462495e851f02d6) (ReplayFast.packedGroup 6 0xabc86f4031805e37ac045803084cf399c73085211bd6187c1bf82671b7206842a582091b86079471381b9087d099e0208061035e01fa0f7c0030107435c017402b80ba020a007c35b001d000e6ca8deb000639840d3802b1cce396c310852d00120dfc0f78db90a96074c06b8e69049f347c1028dc30413167c869924e83df36546f580031cc2069c0158e67005e0024740820903fe07cc0f7843e841300bc0308deb1cc2069c004837f1cd2107c194808303df06cc713411981ba33e2001ce671bd600ac72d862100123654296837f023236e40cc81d31cd2035c68f82051b86167c2e187db0fbe0eec77e8bd7000620b20e9c1990a5a4a8c3ed87df01d23bf48d480011059046601781b70231072e10581ff1a3e370c2cf8eef1af104660178deb005600247408e3900b70bc472d402b9cce37ac6ca800906fe016c67c802b1b720464730861f034e464c2ce859f1cd207fc6e1402b806637ac296800906fe066441687350e7e0eec0b6918d00550466017835b00c22f940db8e2704b245ec6a4402b819e4a94015405b9cce37ac6ca852d005e00241bf83a31ca600ec02d8e610c3e069c416900b0e7e10a40b687b509ea15dc3338bf880b7365401d8e671bd614b42b480b71b720664416860520161cd439f847501d205b49528e6900b607cc07ec43f037e389a02dc3dd00e230dc61d82051a3e01648d5805b02f6154419d87850f5a093c1018e4c816f01840db8096805f00bc65f8deb016e3d82075cec10412301205bc009075203aa017ccbf1bd603ac65f8deb1ec2399c0178cbf1bd600241bf83a31ca614ac05b8e4f1cc2187c0d5922504f2413a017ccbf1bd6002401780eb1bd60ea47b040eb81b233e2017c00906fe37ac7338d950a5a32fc01781a5105a1cfc0b692a51cd2451c6ca8deb197e0694017882d0e6a0eec10280fc816f02d4004408d869a3c5a007c63505250026007808d0012439c07581191cb637ac01e81cb016e026417841cb81d6046472d8d951bd600f40f480ad1b86072c7308623034e07bc2d382670652074c72982f30bb614f4420832b1b720bbc2e9432b834e0c6a177cc39187a018417782f08637149c2a58a7b0fa21f4c074873702fe000474b42ef82be158485292750ca2474a133c1a713aa394c19681d283df39842938deb034e396c734864703de0ca48d987d10fa60eec39b91b500063a5a0e5c1e91b8638bc72981cb1cd218b4133819722dd099e0f783291c5e074c72941cb807a30e461e81cb06520d241ae81d3032e06647138db92536392423741d387ee18120e5c03d02e2065c0cc808300c236e20b8d0e90e6a03a41dd92490eb636e468f81b723dd04666ca8deb007a137c08c90d91b8605c473486310bad046626f81191cc2069c1ee85b9014e07a46e181711cd218c4892841d1a3e0ca41a780951ca643a492286050e6a12dc2a683bb0f76074c3c885a5072105c608c8e610a4e069c0b88329069e46cc72987d30e6e43a20b8c1191cc218640d3841513aa0ef47298eb1206243a208cc63b211d03ae8738cbf1bd63d8465f8deb1b2a137c0758e6102320ca46368527034a1cfc3da80d3070504666ca8527197e37ac0d2841d0c6239a40b88e53244a46cc3e9873702ad03ae6ca8deb070e394c29884df0c76107419483dd034a16e40539197248a181439a84b70a9a03a41dd87bb01a61e4468f839106560dbc73491b5250201146e1406984ce11ba004c08d0012003c6f580690232435c73081a101d504ae7248083068e0d6478d41199cce37ac26f812b1cb6188401e8e1f1b86167c08c832903963984324852102de298c0d78db88397396c7338e2f037a394c53183850c8a0fb42fe8a5c8233137c0958e5b03de192408c81bd07f62942095cdeb007a399c8c78e530a56387c6e1812b06520d6c0e58e611a3e187c77680eb9b720184075412b9cce107420a83bd07e2347c7b9860f037a025c31a80610e8d01a66f58009011a30e461e8d9500d2065c0d381991c4e39846dc806117ca4a6c1328d3923d9025e01e8bdc80d3399c6f58d950012023400780690652025c72d862105de394c717864902560fdc55a412b9cce36546f580690652396c0f9812b05e3035c68f412b9cb60bbc7298e2f1cc20fdc20f812a85df0e143024097865214b41ee834f06b6394c7308157248a187c39f854d0f6a1ef42bc857d0f6e15247cf40699cce36540348e5b012e19240f7c3f7169d025e7178e53070a0fec30240699cce365401e84df083a10541de8f730c1e38bc31a8e531cd2055c2ce87350f6640246dc8061201900260468009008e32fc0078deb00d2065c0d581751cc101a66f58cbf09be01a47b08deb197e025c19491470397399c73085211bd6187c0238099016e07946e1859f02de36e41058e690c8246cc2a384190fa20ef4755416f8a9615e43da924e812f37ac65f914722b21072034cdeb197e399c7b08deb197e451c26f8cbf00d20d5c1a28047013229d405b8e6903ca370c04b8db903623fea04bcd4f250101a68a38539008e107420a8a750c1e0ef4734859d00d236e40d8828a80d34a049439008801332fc733800f1b2a14b46f581a508aa1cfc3da80090652034c68f80971cc2187c8d98a7b00d1025e7b081a508aa034c68f87350776137c53a8e69012e03f62748dc2812f069422a80d31a3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19a47e986990d6e107c2dc9089076a2aec1818aa28baf2aac89a8ac88a570b6405586ef0b4a13c4277852b0b8b0a9c4868945257e24ea295c12f053e0a9c2eb821f05c61db43b787710ee604943c8857f1df21edc7b687f102ce14ac4dd920b138914ae26386ad129e041c66682cd257214ac1f783f9155e2adc5508ea51e0914ae26f821f051a01cc29585bf0492482480a862b1ab63e042a392a88a572adc0938aa10cd241f4761842121aa14ac74f8a8311422aba2d2c1510b4a02ac2e1c2a71286270c2a88107025e2afc77b8a99158e44d455445a58156137c2d0c2a70b4114b6296899c8b43414c4e14595854e2b522a8c4c709ae100c1b981331fd60ecc5f082f30a2a15422bcc65d0eba2e622bac2b10ae915de2df91088aeb1da42498c648ac30b34799455186e63fac1d9877b21462f8429e90370b4e117433d454d84c6301a2a4c7ef0c5514b648e824912fd14ae18b844b0d4e0d9a055c2a701561bac044436f9dd602e457c40ab81560dbc37382a715ad13e64718b6089d302e457c8eeb0eda230a1b7c0ab02a204bc274839106de13de15389c486df0a7c15886a318ca230c249836f0edd13a6351839109d2238c50644e9853e1a8c15888e318ca230c47888ef09261dbc0168e7a893f1a8c4714391854e2512112c4c1024d02ae0a882a709d204bc27786e7093e08944e3849f09ae137c14f810714fa22344448f951dee0aac1568acb151e10848e7875d21360ba418590750c9e08ac055829c844b13bc097848509ae0a7c35183911e3e3f5479282ab0562486c4da884b137e060421091cf0eba2e4c84d8ca1038a150483a864f04561304319829d1376089405544e9854e13a227ac0d701ba314a274c12f0dce127c27489c709be0a7c0838a7d205e2b0c54c8ef7155a44d456544e9825e13bc14f86a307223c7c7ea8f2505560ac490d89bf136a3cc48e781810c663eea24fc94709a2243223dc0db19b111463409023103e1edc7c9443b93d2092459643f1a24224421f3c6811f250e46340829f090a0e263348628870712140838ee687032c7c1f98b2a86df3be4661407780e601dc4ba4357991e24c21a2d0a714b50cee194859484cb02b4096912e80d30994034432b87ca0fdc59841ef8c16009c0b081ee862301041454301899a04ea0cdc019219500c60cd80311b510bc61fb8a4285df193c919429383620d6c0208ba084f31674341427786063ba2133c3290839093e02f880e833700c40cd8d70847b3b2c2ae86d90c190826266860083df080c5fe41e39d9604aa0e5c4871c29066e0cd8c92836f21cc756844082ff2b848758b3882e713745874171821a05320b6d151060104ae09a8f66823304b442d40fd8ffe09da075d04308ae4472055c09f0127032c04981e281533ec41a6872881270194065408b82960552041c3bb2491016e09686bc808b018401e812a806342440d28199190900be3b58758801f151c2a78db2801314b477f8454800b0ca41884003826a12ca000cdeb000a396c0188e61001e000c0178009023237ac311837f075e239c7298197035e14941968db90a9615e43e887d301d21df40bf800105f900c6041800f9b2a37ac0078e61034e001472d800300120dfc018400f9b2a37ac004802f0006003c0028e5b023237ac0228db9033218b42aa837f075e394c302832924cd011631685550a66169c0af81b70e16082c075400f800a396c6f58e690c36000c0178009001e020c73080451b86168c08c83af11ce394c0cb81af065a14940b78db8808b003c00183e7005d003e0028e5b000637ac004837f1b2a003c73081a70063037467c83af1a8e394a007cd95000a396c6f582f1000a396c6f58e69000600bc004837f001e36e40cc80dd19f20ebc0188e531b8618141948170806307a407e400f800a3f047348003005e00241bf8c39187a07f46e1800f19f200cc018400f836e2f942ad815f0a6600f404c91ef0ffe0d241ae859108de17143478a3a800b000c002802f008200241d48cf90742394c01a8deb06fe0114734800f1cc2149402d8dc3012202ac0da870906521d144ac8db914be02a202dc0451cd2000c00483a919f205b46f540458006001429f802f008200241d48cf90742394c01a837f0062370c0f3809302e500c60488f19015500160018009075233e41d08e53006a37ac1bf8d950a6200143848efd1e0e45f41c44005800a39a40018009075233e41d08e53006a37ac1bf80cf0156347c048808a800b000c00483a91b2a33e41d08e53006a37ac1bf80311cc2069c85085470e6a1cf40748f0f019e02ac68f80050122370c0bf80448063000c00483a91b2a33e41d08e53006a00bc6f5837f06b60e2439a873d01d23c3c06780ab1a3e00140488dc303fa36e40cc91a8800700c472d8e6703de39842908deb0c3e00241bf800300b636e40d0854b01ae093a045c2051b85016e0e58e668007399c734859d006207bc72d8deb1cc2187c017800300120dfc02d8c790fb61ecc0458db9034240241f5841e811701040d78e388063399c0f78e610a4237ac30f8003005e00241bf826719f200c40458e6912b236e40d0854b0412370c0b6c2051ead022e7338009005e000c0f7826719f200c46f58e610c3e0dfc2ce854718f21f6c0b680e907761ecc3ac89591b72068452f9249047a17941108d1f1b86) (ReplayFast.packedGroup 6 0x2ac14e812709ef19ac72344d58cea09249598e468927130424944b58906166c19b449798ce317224ac2b10ea9124e17d84750cde332c216414182a60502208c48300ea0fcc7fa4383898243da175cd730eba0be407a86bb066d050693d8383054e2514055829d08220a9c1c1829f09262b5c2638151156e2b042df8c2b028214ac175449387060a9c2088ad7054e2b0456980ab08161ca434c4411854e0e0c56b894502a227141f4c107017620ca1c1c2a7053a137c14f8383078209241c8c151138d0e0e26f838302a219821c1c4df090a29f40a88339a1ee13044dd42e38632120426a810b0d0a125c828429d82a60a74171833907060544488857912be02ac40c895b07fa02ac40c895b0632259c2408f2d0cd212544a4438386720b8c14e896712d202ac40c895b07fa1a8c25a895f080617b427b433985c60a740558965082218044af872912c220642eb895a85c70a741c882e301563cb419c867505064932171c2e3043e0a740558819053e05441c1859507fa124c2d083e91315168605584031bf50fa61f4898c8927131448f891708060dcc3948493123116564bb891312ea0fa61588f1c8707087c1f780ab10320e0c1f483c70f310fa649083e9123d0e0e4bb83c712250b8e05582e306720e0c2d042e3853e02ac14e85c505c6100c3948601133e267435e899085c70ce414e85c5053e0b8c4c5898d0d7a2612171c29d0b2a0fac2e280ab02a22064153894308220b8c2f6c1331e81175e33a83eb015619bc74345c5853e02ac0a8891f1242247420887291e3e24622cac0ab10320a7c4bb8973082225d4394815112de1af448944f985a62ff227bc4c50156206420183730e52333c09983b30086360214ec29d24f50ce626284f9025e1abc5fb429d8672054414e829f0a3213dc083807509063f1c577451980ea120c2eb44f98156135c3948487025e361c1ca91ce86730a9c055881902a213e426284d70d5a3cb419c8283185204bc27684b3072a0b348e78e2b137219d41568bf51c8d13e60a882a70156206426284d7053e13e43948487025e2fdc8e785030a16146428883951ad23df227cc4f9155915e605585f0853b135c2bc829d090e04bc8e7875d072a0c2c83a8d86853b0a742ca80ab0b41170e69780cf1c1116867968675173249fa2bcc595015604cc09787290af219d46868e8701ba382219cc0ab06711656055829d0707104419c42e381760fac6678d290336466a14ec151053a16540a8829d01560a7c1c182a705c50e0e40c8b1d0b8a279454c872908062cca171cad3242a270a14ec0ab026618042088819054e02ac3948675053e16841718aad00ea0a742e1866907063a1c06e8d0c8b8738fc5ce45a18cea0a7c36085c30bda4abc2d08e8701b63432360c6a30cea0a7c27c86991e3e3f541588a0125660fac74344f98d4613e478f8fd5056227b235dc7a902351ade083862780ea26da300c0ab223a115c31345f18c1603aa2f3c07507fa333a2ebc3fd15de111c2b68a810ee117162f88b48844b12fc11240ab815618022e1d0ab167916860838485083f1a048a242e3967e3ed44f441218212121409087cb1fb10a7671f8a0e851f135c35d40ab82a20a3c2e282a7053e02ac038829d051e0b8c71f8aef0ede2adc56483f9083d0bae17189fd15de38fc1fc876f083e2832171caef0ee21edc7b682ea851f168414e8151051e0b8a2d0c29d02a202ac038829f15de1dc43db8f6d023603d407d82eb0bce041c66682a70bad0bae33487f6853b0a3c0a884df0b420a3c0a885c2851f054415386e70d6e0bac055807109be1b64705828f053a1b04243812f0eba30948e788d706aa3f72360c995141e047c5ce429d8dfa38fc12489a0851f1b6426380ab0e12121c63d828f025e4072147c4d70db2131c3848421051e121c0a880ab025e1d748e7909b1f460d0c35786530c9e4454237829d00c61b0236cc7090156121c097875d239e426c89a86d91da91c2615386e70d6e02ac56580711c7e251a37eca1b1f9e248235dc40d21051ade35f82eb0dde1aec35b84c7015613bc097869918f6426c3ae80810db3193c03146bb82a20a9c35b80ab09ae122c09786990842473c84d91350eba0d541a185110d5e194c32788d700c61b6423746998d460a9c14f86988d6f0bac35f86ef054e054426380ab09de04bc35d842118f61d748e7909b1f461abc329864f00c6020489a83550d6e235c36cc4c709ae3f741479115053a1b06162811680c7017c0318ed68d7b0ac466446bb8d460a9c340829f1e3e289415889be8d6f44d4353c4d70d7a30941a187268d3325147a88ac88d07248412489828cc34a2c486462b897e3cba055c0ab0c030bac93d45f1a1562cea21dc43b169517b685589e08b4b130435d455188422c22295c07513e5124e25f85ec883f16fc77c902b083d0506351821f0562041c0a091f909261cc2055c1510155107e3c88ef91f010a3e147902081571694055852b09e204cc097841f05c70b64377829f054e1544486821f128a3e5417182ad0eda24f449a91e32111179e50691350d7a27cc17c807507fa2a4a20fc29f054e15441bf821f05c61db43b78771024a3be43db87890bce27143348fd320fa3e4c34c88b50d6e112c20f89bd0c3a0efa2f3c21f05c61dbc2bf81670ee23db43db8ef90eda0dfc0838ccd0bae)) (q (ReplayFast.packedGroup 6 0x27ba386c68b23ea18aa2bbd1f50d16246c12485770ed11a2e23e91f51c5a0b9c85789d88c570aa415d8731223e1bb411186cb10ca1c5213ad1f5029e300413a862b16162e5487589988c5730040a791f504ea43bc3458a090c56246a345d0ef0e1a3e4c7e787b70d162a445cb470d92a6201c4cd427584ea12ec7ed87bb0afe1dd425d8fdb0f7615fc386877ba56627f448f910714191c367ed87bb0afe1c340b38b9d21722c123bacb03073a03d4959905f141909d61738275251e38b44e84773943627f48428a048ecf18746f1425386d200a414b822f164905f60be82528e8f162447f87670e8d1da6376873087c709541f1473184aa1cc2028c0871c724774028475783aa42940148899008e07ca3a6c1d5248e083c31985fd189e466c0d14715a2622852388d29d141d1bee25c84b7024d1b1607d8fc88887041c1f28aff0df21c742218122850b065c142468b8ee6041c4e94683a4ae3fa2226c55b078b11341e28d7f1ad509560a982548bd711dc41d448d8d062682226c3c518fe066464543c5993635fc6ba42e387421dd2151c0bb05c509560a786c504aa0a8c15d81d50bd6450c3a682590ed21d5436f80b1078a1a2c09691d1244d0f1615d81d50bd61d3412e8259041e0a8c12a91430eaa02b48f984af177a1bec114876901621d5c063809308e238e405c80a710ea177436286df21ba1234345817720060d8c03983dd01c21c4438a81251eda048c2268107078a280a3b9cef716011d960398e3e8eb73bdc5ca46df94ee26b2362c14f057607542f5874d04b2083c15182550df647cc257914304521da43aa80b10eae031c36f847f10ea177435091f50eb640fc3dc8f3d0eca366c3628a651e4229a23b2c9b305ce29fa3abc1d5041e313c8a18bbd00521d5c8b285051e6e07ca3adc4bb0dbe0aec0ea85eb0e9a096410782550546450c3aa80b1014e313c05c822910ea07848fa82ed0d16400c1e891650516031c27f860d0c920f7476d87c50e321d6a345c1d50d1607ca36fc2a304aa07543a6876910ea17748fa86df126624ac49883f71a4d1b7e151825503aa0aec8a1874d0eaa1da42f58259041e313c43a85dd05da1b7a3aac7651c1d1b7e8fa866503aa083c8f986af0d4204b40738c030eaa40fc06387b91e7a366c36f86c48ccb19944904769816a46043b2c7c7009607c23adc07301c11d5e0ea9247041e17f4065475583aa491c10780cb0bfa0f2c3d78dfb051a067c6de474d84aa0a12345c1d5248e083c8b78e390f99139668486b31a19094e084868b04a50b9634086a31069094e12989230d8908e66c582391c2509560a982548567478407f870884ab053c13e84e5054647d415982551426275c48f8a1b0976042423f8dbb213e0aac4f9848903aa47cc791875484ab09f41728ba316161a8c12a903302f202e415d928285cb139413e839d097616940838b0701ea0b943a8909f0e9a2bc23aac6af21351d460838ae9213e2db43a6cf0d10e6483c8f945a59342255c7e18980856709f48fa82b30b4a1d5c13e91f505661d542d2c2e721de09242bb84851f26200c3e48751100e1b2c57b45778d9625f2159d1f504fa1d341598a171426275c48f8a1b0976042423f86a30b4a27f42df915d0f761ef477c8f6d0aee3e4435a45a584fa0a8c8c082e521f10ace3a684e504fa47d426586ed0eb62e8c5cf8b0b05663dd440f8f6d0eca2e042df85a48ecb266415180b523020b9467e80f5023603646f6475b873a1d6c23f8b07207e03d470780a70eca1a8c5748afb20691d9623f903f0f761e445c38ba50b7e0fd483690348eb726844ce8957130212ec5bb474d84fa47d43a687550eaf246c50a89d321de121435187170cd204249158c8105561fe42ee8763248e07540bc88450bd51d5623e86691c5a40fc64389d88e9b09f48fa82a305ce43bc124874d090a3e4c3fc88031e7a1f243a89023100e0aac57b90f923011d461518b83247246023a6c27d0dda0b9c1248953133625f435182b3016a0b9467e9033019e37b213ac7c1123d076e92f816b02d2373c177907503b609d23a3d25f0c7e18cc2c18fc116491d1611888548e7711fc0838fe71f4116ce28085090b651b0636085768b4f169c3064739951a42e456b473185764942393c4ab0dc91c6e376908c8e1b255c85c89a08dbf262c790898083bb42940ee86de8e1718446fc470988b21a3453c46fd9d9a072236fc16b0a391b662108c468d830fd44fc45b39ec638642d985a703e501160d980448637067418d46bd80862e1235dce31178d1ac605592048a3702ac8fe41cb8986072a047c521011d02a60548f1683bb1ac40ee437188ce0dc217ac51b05e9061e8358186805b0a8401640238046424a34fcaeb11351a66055869e8cd7145c7c2466189862fda300c179104d17c6064802720c1078635881e08bdb12247e545d795261ef22e2c3ed164516861738ad689f312ec77d414189f20504013459b830a07122cac2d51f89044616b860b019204422bcc66f0cd2264a055c15301551356124898a853b11e47a641418c1649a2055c4d5098e02ac0a0829d09ae1084394848702a204bc84d91cf0a221a3435486dd0dbe12cc1e48dab222a0064008901d067e3b5c169811689ab1354055867502823cb41538283159219bc72344d582a202ac0a08f2d050619d405584df09aa) (ReplayFast.packedGroup 6 0x11dc87b41df866a022418583390dce12044a1821f03be0a3c3338251015619d41508de889030c2c0ef8fcf051d077e185833502a225144e2810703be3bdc03e433986160cd40ef808901561ec433a85ca866b054c185c9410672022419a830b159d0ce619c814f13810ce6567833909022b4456782491566133415e86ad09b60a9443d887d08421b6491b8abd15322a9c43891351baa2a22240cacf0902022419a830b86162702240cacf0d0221ec43e82d9029e1e8c4e08249020e2acc2dd8aa71532111c55e82e915990c2e1858a89210e01f424286850212053c141922b0cd20224402904b14420a843bb807100e601d407a8aef087e2a9c4398acd0b1a1bf2185c14f01122b3c7dc8ad1022621ec43e868105a2462c4a0814d157a121405c80bf018643dc7c98fcf091e13043fc807d156604949068a8b06150ce67e7807c866b0cd416c813d06722a2219acf6505b204f419a8ad08673270404491b9159d0cd64e08089056225042288ace861744d455342eb80ea3ea41fd85d6851f094403e427790de28b440f865d1eda1a743ae425182a2054c044827704a2121c261884d109624344dc848505d648642098391099e26d419c8303143e0a3c234909485d709dc0a982511372130c4e182eb185620644de89bb0f2a077c4e342eb82a6077c377427782a609441858089090e130c13b856d07fa146410f8f47066a1acc2a44277890e01d413b848104a205444e1878b0e8226ec4de82eb0cba412c7f989b484ef09441c8825104ee0c2c240848709861a8c0a889c3109a212c0a9808900f2133c21f89b5058a19a41f390f719021fe424784c10bba04944dd8f3105d202e454589bc899f21448bc427784a209dc185c151121909de1288277072109461288d2284ef1a04223425189a20b6424384df1ad209240ef88891912251c0838251151e09dc5568a990e3e3f9213bc5bb0cfa0a3a128c4d1027a0b6426f81df128e09246448889090e35a426182ad04a23f2c871872d15aa2be417491fa83bf121c26180ab09ae1084356883f059a12cc14c82970aa2077c26180ab08420b3491b8d25107e2e4c141830b0d1a194c2ef8d7303fe19dc7f1827706f90c2e74c866083bf130c0558421059a48dc35687c3052e34942438d6906f23dec796822b061613c4330812d076901f603e8acb03be133c4df82b11f2a2b22267c4cf02a22b120efc4cf1a462b1203ec4cf158a348c2678ac5127e0b64055887910ee1ab40a889bf107e0b345638ac9161a0a5c0f082490e3e077c8dc8127154a2a1c2458229045601f433a87b105122d8a267c52b137e16f40448ab1150e133c5658f01053e12ec4d18ff3158d133e29589bf15622a1c49f847f23162aec1f684cf0f7a1edc1f38ac88c2f1bec7ed45bd8a56053c4df4577887e486c864452b85ce2b2212ac25504e1098e131825d052910561f783eb16390f8e30886131cf90afe8b18e071d1a188c74242a9855237d46fe86131bfd0aa6154861d0c2e380a154c70b1bed09c6637861b0c423a2212ac6190c4639fa0edc375076d066e25d873a82fb054c0be814f03b618ac509417d83b618ac0be814f0cca0954154857723ae286c3518255055205f415f81db029e18ac4fe8fff0f7615fc3bd83f7123e218413891d70b7a0f8c20a87730a560a342ee819b233641da332c17d055209548fa871a873f132c058812d20390ae6058927083b70aa412a817d211a47d437682b90c560e7c083875b0c560aa412a817d211a0afc47d88f9223e1b2c5c083e316ca01d41f985bd171a105408e800b01ea076c04345bd857e447c11582290bfa41dc92380c1018e063c3ab43e385520afc88f822b03aa450c24490d514f204b444c87c70b9a06047e8439f857218ac4cc42b9873a0f8c315817d057247cc35082a9223e08ac11481d52286078412a84bb1f421eec2bf810702ce40d42dc889903e602c4056812d1b9e489c09388f307ee225c2de816b14e1076e26582711c1e02c405687ff073e076c92a439f8996383c05887d924521d1c2a0839e87c747d4315876902fa053c154825505720f8c138911703aa129c35786650302491c7e8863302d620a2332d11f04520754498874d0eaa243c0c680b1015a04b48b287d88b67144c2d9462b82fa053c315857723ea19944fd84c10e2a1a8c86e8485055219a41f38fcf0e2e1fec50482ab1df2132c35a85b903aa22640f9812d247a489a332c14f0e2a43742428107057219a41f3913f100617743e4924723be060436f462b82fa0ae423e903f0f7a1edc17391f50aee053c154862b0cca0fdc345866908fa40fc3de87b709760f9c9218f8f01ea42a434b89f48d1711f481f87bd0f6e19a41f387108ccb0f9c4ff462b829e0b9c25d8665122a1a041fb86691fed16960508d868aef47d43658768892f3db43db919082fb054c0be42bb8cde03ec6d742759d6a125c06980d919bd05f60a791f50aee05f4585862b142505f68fa857704ea12ec15485a508fe40fc3dc87631e7a0aec50d89d70d464164155817c857711fc81f84cb05520e743458b130d4640d42dc82bb222e07543578f2303e648cc913468b89762c1c07a82bb0ea1169648f839d0b4915de0a7868b055215dc4e9824915ee1efc58145778d1647d413a82a90aee1c3450a84510556445c0ea86af1e4619a484d904b0912))) (q (q (ReplayFast.packedGroup 6 0x4bc096813e826705f41bc815d02c6066c09b813303bf383c03e419b8de235220bec0ab027e04b4341413f9b0a01f2088c1f300f904168f9807c8113005c0b090c6804f0a9c03e402586f2055200bc379002e009c51481550192005c1bc8a2902aa35a422d82cb0299007e07a8496802f4ab401381050222005c00f84c718560204282850d0112163c01285170ce20bcc7478cd71cee0cc41f488b68223022401282d90dde236c082402586f2009469988ac81130c2c0824025820a009c044802502220de444f4111820a144c28288d920aa077a012c37f022200941bc813e804b141428985d3020a02ac01382f3002e0bdc01286b9080e3ae48588fc1040a41bc0fb81bd09c104fe45688a3113a3e944544111820a009c3a0840b1f821774088813f0dd622b445188b1113a366c7368d18827f0444013810508160dfc28b85050ce20bcc2898e771d0e0e1474985d902fa4732088c13f020b009c17b8379056e041408888ad1146227c33388e5113a47a41bc8111115a228c3338105113e145c28286710a26174c37b8f6b1151044695682b7020a044417a83c7004e17f47e083dd03361eec77c879105ee47a425d829f0d6a1264351838d051e45da1e3c8d505ce214a14fc111056e0de401385fd05ee47a428b85050ce20a7c378828f851e23cc47288be853f0bcc73b838b118e3432088c105056e12ec1bc85170a0a19c401382f30a26174c37b829f120223b41e388cf08fa0b9c73b8e93070a138c42e87bd02221edc8768904853f0de437b85050a2e19c495683e8851f0adc25d847d1f820f7427187bd0f6e3f6414788e519ea2252147ccf51125041608285130a0a0a3c2ea85b9056e0de400b82f7099a02d414f906507ba4ab420288f3115a1de440a8812880b145c28286710a1a163c1bc86f71d1e0adc25d847d09c61eec2bf840511da22dc4188430880b15b444e83e9843e3822147c28f00f90ade1bc88a7056e23dc10f88fb229a145c28286710dee382215bc105056e0bd446488fb229a0de428b85050ce2144c47b85d30dee3daa1e3d0f312010de60be807c8617009c044c40b01110af62e18d0c856f434447d428f816a0a3a152c4bb0542268a14fc02705e60bdc26680b521fd0a3e2668ef084fb47d403e41f783ee01f20efc02705e60bdc54f419b8df6139a082c027080a02262fe8fc080fb077c26f8105054a0554044819b020a077c23f903f0f7615fc26f816700fa132c15291eb025e1c220cdc089020a0a940ef84df128a38b47dc8934811304f40ef8105054a022414f819b110e222c4a38ad7044f11fc81f87c50eee0b743de87b70f763be425d8f930cd2488471682b6820b04140cd8947020a251408281df044e38b449a42279e0204140ef822704fa1a4c67a85dd121a1b34147427d84fa04144a2427d857a271413e89b4851f3f8c49e422783360c2a082c22706f2041441781de820b04147fe80b9051e0f1c03e84cb0336077c3de87c50e320fa407a813b014e10fc556807507f6038221fd0d5226a2a521f4c28f0336125c56b43c78336077c9478ad686f3066c147814f0617271c2d081de851f04140ef847f09b61a4c1648cf50d5a1774780830b217a40fc3dc87bd024a1edc14784210996361c91b836b1fc60de41ce89c5138626f47c983ff24c90a3e14781de86170c2c0ef428f851e01f2185cf6902090af617381de844f2bcc0ef410583be137c1138155057a4b1475b82d724be07840598027044e0224185810903be11fc26f903f0f7a1f147b687770e32048c03886f723d617ec7cb8a9703fa04142c483398506071a185c2bd03be11fc81f87bd0f6e089c26f8a8d19de3e4a15ec19b151e2b5c13ece2d03bd089e16c81df08fe089c0a787a3136a132c4e2903f22b61ef42f689b8844f077c23f903f0f7615fc0b3807d099610841ce8b0701ea089c26d82bd0dfe1c247f1422783be0b9c56b819b83be089c0cd890d08fe40fc3de87b707ce27120cdc3c7067202240ef84bb0d460b9c185807d09961afc4a2839d054a11fc0cd8fa1156e04ec39c807100e640d42df8101087e2b4c13e9294878f077c173830b00fa04b41f48f0d078d0fa60ef82e7025a0fa41ce921f240204b4099830b00fa132c21985410092436453c90270ca63b421f4c30b00fa077c43983c79556251403a819a8673077c11384df05b20552113c339029e02241138f9912690ce611381df231624f41f689450d023ef2113c14f0112089c0ef847f097643da113c08903be11fc185807d110221fc441888509761a8c81f8f9905421ee43dd8a8d09f2268c0928ef91ffa19743318d8d0172030c8c580bf158249d41138aaa866b11cc25b90f686170c2c04487e903bd041621f81df24363d4c03982e102460aac082814d017203242bb83ed15090c2e21482d90f450a3e25b8ff883bf0c2c691828f128a0ce40ef8335020e289c46141df83be0a3c19a833906162aac2098945078e2b0418e82b10bfa13a41ec43c786720a3c4a283e90669077e19c8335051e0b640ef830b098e1bbc5698481155630ac1e38ac089030ce41478945020e2b4c19a82b1043e200223bc60920850e461508e2686730c2c147815113890cd614781df15ad0a3e185828f06720cd47da830b03be0e4219ac33506150ce6185828f097e11dc87b81df128d0cd614784bf04a3) (ReplayFast.packedGroup 6 0x6845e98c0f0486306a0d0c1a1185e2f541218c4a834310841ef860f03422f145e482431799068625186090bfe068477643df87ba106450883bd0df6139c3e2871901c235e404a928901790e7e01385610096141c2b043938fb203bc42a436b88c211742138698815702ac33a92290a061982193c3c71f5a00a2172c3e11fe10b86051913302210b0602e868485470b146a64297820e0ac41708a1d0eda1dc424e8f3d1eda2c442694119816a046214ac0b5073d09961f582a2836f132c0db4263897e0b92128c15f0c5508ae0d990b483c30b1492f82f3052e078411582a682c7058c32982a6848f04cc3f941e3826a078a0b7c1a102dd061e05882648253497c2864123858a061a07cc2fb08ea346407bc7a70b321e9c3c987a1024a0bec25e8843019a3e72016c2fb07bd00360ea800d058200b425e8250805b003426f82c10492054405586a30982479c1508669244243dc155881108e2121414c82950ebe246435782230fd6091a006c2c1015600b4158813304c60a847cc800d12ae0b141ab8ddd0d5e086412d8930801b0a8426086a30562041c4618a2b16fa319424a92610eda1dbc3b880f501f203dc22286890d0e04a42ce85c11dd63be47b6812315f2330c02a88ef11e20032131c2b1015610a433a86a305423e64471866f0fca392a12dc1810d363f44247816b022100b616082d902a200b41f9832901560a842498a0d090e3e6428d89d7200a098c14483570b9621d46a6825b064e12aa160c1510b420e4c09382c1093e2452160c5a10726049c15882c106d50e4e2d0815106d61a040a88487098616842688915090a133c4e682c5054219a4314913f043217744d581810b750dae46988d1130227f4060c2a10ae900b601681510aa61a8c8f484b101822edc1ab89d6818347a41b58ebb0182031c2fe84c70b4227f4260885f091602ac10c89b10b1a45849358eb307d216e417c8bff01fe120409d865d014e0e4a2a9ca050b4227f41f2841305b2183c05582a11f32146c4eb8289032e06042c68db10afa3952016c5a116a213040a889f3056222f445c84df005a154a34fc22905051a6e28584ff0d351a767e78a0e8afb15f42a591b70fa11a6603780288d2f2904493460997e22fcc3598bec8bff12bc25685ff175a30b22ebccbf19ae1acc669408980ba0222154c271000e18242eb402d8d460a8401682a91185175e2eb8c5e8d1b02c40b481f889eb09c414685d709ea317a345cc350506072223dcc6101ae3242138c27108f51a163fe8c1501011a0e1f68e328cfb324462b80dd051919de52d89a914b22554494409f813e058404483c71f3519c606d8c9a8ccb123c15385890c8506262c181888cc70f641eb8457217518ae04c8067005118762c18d128c1313d46e980068bff311462184b289eb374c27a43df87be39c21e4c3c906f917ce77e882c825f04bc42a4085865202122f6c2f50dc9175e06b80d118a909c606a827088f7337406f847a8a5314a42eb81a91add177e628861918910e961d28ee48bb30eec77a45d7835614a22eac379050517462fe86c28b9f33cc6ed80cf1a35159628c8565091d17361738ba485531db43b78eeb1e7a3be47958bd881e703cc01442719ba633740668ce682ff05fc4b142558552095430f82708a5b080c0b8449b8ace0a9a227c1d701490516202864080fb291c1bc896520fe050c25f837912ca01f448e82b105421fa4337851316b23a8c4058817089e3bac3bb82c5028a0b7c06b869880fb01f40a8851282871afc03e851302a626444b28487133a1bbc0a8891d0a5a0ac4437911d10322084411898912e61e7465b80bb1516126c0a1407d86f225940cd899c802f005c03e439f873e01f2129c25300f9172e88f807c8b6716cc03e41dd83ba01f22e4c75500f90b8e171807c84cb099403e450d8a1a01f2274c4e900f9171e820807c8b8725ec03e448f891e01f22dec8af00f916ee923807c8b5f2c0c03e45a18d9601f22c7d07700f9162e950807c8aef1a7c03e456fa1c201f22b6cbbd00f915868c0807c8aa3172403e416982d201f20f5c1eb00f907960f2807c83d307a403e40b5816a01f2058c0b100f9079e0f3807c83b3076403e41d783ae01f2056c0ad00f915262e3807c8a57173c03e41f983f201f20fac1f500f914762e8807c82d705ac03e45198b9a01f20f8c1f100f9145e40e807c82a7054c289c379245e1afc3798b41092f009c150800086af30fc03e42b98dce125a03bc07706ad020e0748082802f005c15c4253802e094a15ac0170569077600b81dc84cb005c13240fd802e03f20b9c01702e505c600b81708a1b005c5924505802e1c920c3c017030d008e00b802289d3005c81c44e3802e3c42270c01720c5126600b8bd0892f005c2f941cd802e0732247c0172149043600b810c8903005c93a4473802e476221fc0170add10c600b8f7c8857005c94f42e9802e0ba2202c01723ed0fb600b920c87d3005c86243c7802e1ffa1c2c0170b5d0da600b858a8617005c2ff42f7802e3e5a17ac0171ec50bce00b8368856f005c76842a7802e1472014c01700510a7e35182ba83ab075403e428f9b9234f42158dc483e70a3c0f983e507da2dfa147c3ef07f20ffc5b841f397160fdc5b9419b897611f487b412f825e2372099c13302c2058c2b0417da0ea35ca099c133026f)) (q (ReplayFast.packedGroup 6 0xa02022c027107e11840fc811106f2026c0fd81fd0162011209ac0270bf6417408881d906f207e404b883f016a04d4321814502aa136c89c812a828b009c2128edf07c104d601381f90162044404d84610bf61afc307802b026a117c2138c39181e30cc37280290c7e07ec0298bbb04f22fb209ac02703f202d408881d909b604d4059812a826b20fc01240978b32025c0138111040207f404d84610bf6136c0ec81452236190c0e28135007a108c02e80c9021a02041d38359068e1b3c25541458b1210140f54135804e04440fe809b0bf6190c0e2803d00ba466c2048080812f20fc04b82c305ae055206bc5f30fcd02de0138e691a3e36e402c8278812f009c23085fb012e05143704097804e1ba42cc8111004e026c230883f0d1a01160b8815480731a8c33f402b804e00ac7318de5016e34740678cf70072025c7338637008a30bc06b813525621bca06bc0271bca02dc68e80cf016a33da05bc0270056398c10280270056398c04b80391cce18dc89280b503ed025e1d18039804e00ac7318de51cae035c68e80df1972017431487d7040a0442015c0270056395c05b803919ee025c06d8cb900ba1f5c7114097804e00e467b802b1cae034468e4039804e00ac72b8de50072035c68e4039804e02dc02380391972069471c4039804e37940d9802b804e02dc01c802b1b6a06b4711402b804e00ac65c8de501a6347404b804507ba1ac40454097804e37940158cb902f2177405b80d919ee07941084039804e00ac65c8de5012e36d494087430efa036467b80b70c22009c023817502ee474472e8e510072399204bc027005632e46f280d31a3a02dc06c8cf7008e019c04c804507ba057471186b102aa04343828186808b009c73382ed1c4500ae01380b7034a009c0228db5033e01746f281a71b82168c0fb80b700821774015809706520d3c72e85031ca214940b74045804e069c0fb8c2f186201120cfc027034e370405b80411bca067c68e8095252636d40d78ba105260ca41a78e5d1ca214948d987d1077646d20d3c0271bca02dc0f28cf70c52069c02e87d6834f033c68e41a58372388a0cfc027032e02dc6f2819f034a069c65c41a5816e067c02381970bba0794222419f804e067c68e8de5019e33da0cfc027016e069465c81ab1bca067c0fb41ab804e37940138197034f06ac8018e5c834b02dc0cb80411c7102de0138d8f016e0c6c0d381a5197201740fc8027032e30bc61880971cba067431541a5804e06946f241a7804e02dc18d81f9034e32e402e8de51b1e04d435e8e510a62055c39f87b505820ca41ad91b31cb9069e013841d034e36d220ec027016e07f408841a7804e07e46f2831b1b1e4a0421c81a687470f74358431b804e02dc1d18cb90c5207e40738609004e02dc72b83a3197218a46f281f90c3610746c78e5d007a403c194831a883b06fc07343a3804e379401381b381be395a05bc0271a3a379405b80d31971069e0138c6d02ae39741c38e50816f009c6f285991b1e06cc05b805300c236d40cc91a90e861cdc0ab8e5107460d3c8e484d0816f009c0d980b70b3200f46f28d8f0c0239740408027034d06ce0138de50366347205bc0271bca347405b81b381ae395a05bc027016e10740d98e22883b009c05b81970b3234746c78db500b246a43a18737004e0f740ab8e5107460d3c358841c816f009c6f28d1d1b1e02dc6da8059033246a43a1873702ae39441a78086816f009c2cc803d1bca363c05b8ba11cba069e194834f0a4e069c8d98e510fa600ec39b8e968c5736d4022c0451c4518a60138e2289a3399401384d10c2304b46aa4609836636d2300c0270c7e399a0cfc027033e07f46da42d9804e0b6414183908bff009c150866f1cb10b0601382c08b9b04cc15343158a160c522e0c45f093516de013869f0725166601381f88a5306943008d64896f14a425b457d86f20a22188c1b9062115d60a18a188ac315847468e8b0c2a38021e4cd0b01b233521ccc399079115868c18e050c22187c7034553809629ba1d3c09b00060e9c59b452f9c8e090c6a8452d804e1f6228fc20504e914367418e7d0c3e37ea283c5070c421d9a283ce550c3e3782281cde51cba186473144d3830647040e344d1848609146c744cf83ae0fb224dc45d084a126a195c32b164d12de656919918e9127e102852c893b080427a449383b207320f5c2f70dc9054e26681ea829f2d240a781530b9a2862240c10d09c109ee1e3827a847714bc2988e72846708cc63b8c7d046e31ca119c2331946090464f4233846608ec65e446182ba058408844539b9608dc6e64415882a2ccc1fe8b16888b470403f413b898e04ea1a2c697001a0d14853807312ed0ad615a8d9287d30b3458643e185020f7e1c98744873f0bdc36e436b9b4209047494369855e0ab44d94365896e1b12178c2f114910d7e281909a841b35bc3f18da683d702d41dc4129804e04a402784211f62109c0818560836302b40144129827204a40d0c4a303bd04e62108427225104a6096837921ce011c0ae84af095a109422e845302720d947fd853906d216140d881e503d616dc21281a1041a04a20d0c0ad06d504e61cf845d08a6435c1af81eb14e604e40ae842300e2439c02380a70652109c056802900a642b403091d10516147c0d084f1051230a20d0c155027a) (q (ReplayFast.packedGroup 6 0x7c429f85d2801307e40758039001209f40aa403980ee00e410d41f980ee00e40fc821b84fa2daa0fcc1f90012168426f8039107e27d41248b5283f300e413e8b6c801301dc01c80eb02a216f43568b6b00122db20b8c0b902e102fe2e282e080ef01dc05f82a501d501de075827d007205444bb821f00ee00e44fa810701d616bc07a82a11f0612145b6407786f209f401c815113ea25dc5a9811f16d900e611380eb007207e4006807713e248540d8407781d600e4340822700ee244c242821f05420e2203bc0eb043e03ac10d86bf1cde25547d786770452252a01cc22701d627cc01c80bf001a2da44ba821f0faa0a5c7d78af100ee08a62ee81d5058a420201cc22713e61afc07584df073a00e45a88b6905421b02113c6bf01d6054405f81f912ea11fc01c8b69054217d20d8c00d00f903ae1bc80eb017e06c4590895b08fe40fc3de87b707ce2c7a111c0b509e906c61bc8b1f06f206c407580bf1c5a0a6456c41b186f2276c07580bf05ce2c7a075c37901d62c540a889db12b6047c58f40eb836203ac305904308d23f8a075c3790b4206c411186ef01d5088e2ee8379164206c420185a1163e1bbc39485eb163106c61bc81b104fa2c820d8c37902a2276c13b85a1082a2c742f0872f20921e744109007163d00260d8800904fa055416581d50ba105560aa803903f3066c05f41b185ce02fa0aac039017e0b9c4fa4039817e2db401c89f31a2e09dc0aa87b90892209440480b90bba163c578415591763aa47ff8b6105d22d4201cc37916da02fc15089750de200e414481588073124457882c70b1608a4089847f117600e42dc85c7093102fe1bc815506f202fc09e8b65163602cc00440c386f23cb476786f6817f0de409e8b65163602fc576918b001102fe1bc8b6716360abc5b3822316c9007e05881b08013002400f80248013007c00481f912e22d9c11182ab055e2bb47e280bf0186089c7e78b5e844f044c45984cb07da077c94b80b109c5088e228897083f300240cd88c1118a07e44bb4009803e0024113822285370de437b80008497012424042278d5a0de43e78fbf09d5088e35f8aed1296224444781f98542089a004c3790496117c14182a10cd205640fc86f72296373c004401f803e18440a8827713da18a44fa86671fbe421c4e584bf05920a6c15080fb04461d82314c00d0bd617844f8401f803e18460a88912882f0034377401f86f21214243827704fa1844377872902a2105c4fa89f1200e178440f913f003e3d7a308c151001a27d213bc27704fa2d7213bc37916b618445ab896d162e18a44f590f104ee2d52314c61102a22d5a308cb5b0c222d543338ec712d918465ad8421099625b4334847d207e1ef47b687b70c2227ac4158fa716ba03d42d784388c230b9c5ad459589ba13ac8ea85948c1300f402085988c030de40c58193050d111632c86510889171605685c48bf714ac2f9c0b50b3116962d282388b8b075c0f845a5848208fc6b042399b4a08e41218d3a8adf02b405f844e89fb132c099915309fa00a42d2821288ef18c40fb432b86f20cac1fb85c482ff0de40bf43ef83aa15ba13fc32308ed021e1bc827f14720a1c51880870b62087c2f986ad1816480c1fc83ef146a406c51b45f386f209fc51c89251462021c2d8821f147a28fc4aa81511349021e1bc827f147224942638a31001a28fc90c86e7050e28cc0438f8684ff0de451882a104fe05641bc84df04fa1bc22f4c2a11e71175e1bc86f1092d172e88681de8b93029c2cc43018c1a0afa013c0270601141e01385068723009c1c84453804e114a230c02708c10f7e01383de8727009c1c94233804e08ca09dc02702750fa601383e88b8f009c34645c3804e175a0f0c02703c10b8601382e084b7009c12d45bd804e171a1e1c027078516ce01385b2827f009c09f45a3804e2c32129c02704a5162e01385ca8adf009c2e442e3804e0b8a2b6c0271c2114c601385c28a2f009c5f34503804e145a268c0271aed07de01381f688bf009c75e4455804e16f2222c0271a6110e60139118886f009c80b4423804e498a20ec0270cbd1016013843687c3009c2c543a9804e497a1d3c0270f850e8e0138d408637009c91442ed804e15ba161c0270ad90b060138f22856f009c8a141f1804e07c214dc02721390a660138f008527009c15b4281804e394a13cc0271bbd09360138e688473009c6ca4111804e04420fcc0271c4906ce0138de0835b009c67241ab804e0a6a0d3c02719d906960138ca4833f009c67c4199804e396a0bdc0271cc105e60138db882b3009c7134135804e32fa073c0271cd5037e0138d1e81af009c6f540b7804e0b2c14c4097804e0a6201bcf3b006d015e01381f107520442000c0270001011601380450472354a022c0451a6e08d46bd4045847e351201bc2f70dc500c6293819d0499003e3548f4a8013009c04b86bf0c1e00ac2fd81f9026a04b402280b701ce00c4004800f1b2231dc2ce86a4801f009c307803708aa003c39a8f5b1bcd00de0138cbb18d616742a7803701ae1792007c02706f2015c22a873501d246ec0ac817b1cd2397c12580df0c7e0a1c7104009804e00c43078db91b6e359c642859d08aa002439a87b30bd2179400783e50c7e36c2018c027006102de01386bf042e1b4c6f58d951b72066405b414586f2) (ReplayFast.packedGroup 6 0x50c0558119090e01f41448107029e137c15281cb0c3a1ca43408669144203d420e40ab80fa02ac15888eb11d203045cd42b18286121c03e8335056201dc40c911d00122a642f442b182860cd4158807d020e0c740048ccd0e3a3bac57c80b90d9220242ee858f0b610c76150814300fa0cd41588575080e0c7424a82dd0bba1db41b783d88aeb01f419a86770aea17a233bc8cd119603022f4c8df11c203022bad2c108962df219ac14305623e545d242b1890e01f426f82b1054a2e9412483c1103244740048a99171d02ae5058143054a285c39483dd05b20a8433482c50a36039c18d857d015605ac29d86768287175c289814305cf11fc81f87bd0f6e053c1f381ca82870b9c0a185e90ae9050e1738143029d0b9e289833505120b9c0e543358a2617a450c8335142d17a628982e7174a0ac43f485e902851ac60ea81aa8d4b12c405180968d23043c94b45c98c1e0ce2209c413001110362dc85c881ab103400440d181aa31640688c6281ab035406d8cda8a0f348467d80cd1981133e283802a876318843098dd686c7136c348846e84bb09745734333899e077a197c4ad02520ec2072c36300120cbc19980e5192d0cce196833319290cbe1b180091bea32641978df08d0733fc62d8d0306c61a0a34fced90f2d162640c8008845b101c00441f383b207ca01ec5830b1200f41c940fd8d1e0104010822d062203f223bc4770425046e7b68a93153a046a34dc0170dce2e4234bc4df07e2003424645ab9c6a114c06e8cf0834f03740d345118bd60a6415f45098dbe26ac1738a648a030c9471d42538752094a0f9c69907d204440f885110a2a142405385b9091e140426b84d9053207cc5e1450183e2142428a81110b5616a428082930d2e309c0014699816a07c234bc5090a020782346c2a5057d14a6294820c8733077c0aa83ec866334ac0e78dc681cb37bc1988df4813b02741cc403781ca0a6473a80368d1713c414c440f881e0022290c6d1053105be290816e8cff081408843db8b3214ec33f430b86160f6a344c63d0531152e8ba82a4833b152c0ce886c8d0f1b5410d445b88b60f1c6a1468585ee086a229c4531bb11a0e19880088bdf10842f7467f8b32457c0f8407b80f6002233bc12d0b31199615086648cd70c74004466585320002331c1650b31122e24580088cbf3e24004465b840a07c232cc52b054918ae5b7862b01a2037468a462b921234a21bcc1bf0289005e0ea8016810301242cc40178102005c088403786f200da314c379149d0bc61bc82f08c3b0de4594461186f21a7a305c3790d1510ee1bc843a87e30de41f845f586f2440a045c379011509ce1bc82728bd70de437141ed86f207b22e8c3791c15171e1bc92ae8b6f0de46cb459b86f242da08fc379023d14b61bc91ea8a0b0de48df44eb86f2292224dc379109d12461bc88aa89030de4452445186f22cb2224c379148511161bc8b22886f0de44ee442b86f22caa20bc37915b510561bc8b2688170de459a440586f22cba1ebc37914890f361bc89de874f0de456e439d86f22cc21c4c379167d0e161bc896087030de456f437b86f22ce21a2c37916790ce61bc86f686470de44d342e986f22932170c37912b90b261bc8966856b0de44b142af86f225a2152c3790ddd0a661bc86f4852f0de44f3429586f2278a144c37913c90a1e1bc89c885070de44f0426386f227a2117c379122107e61bc8b4a83bb0de457241cb86f22d1a0bac379168504661bc8b3a822f0de45a240c786f22b8202fc37900be01ac19c40818102102c00b880c8103005c0ea81f70bfa102c0ae8047056a14e40ba858302ba0a4c11781dc802f102c00b86390c5a198c7e680c70102131c08b81bd1efd020604084c7022f0de420580170c7218b433181d503e2031c39484f308b604cc00f81871dc216da040c5490816005c31c862d0e52057487384c709e6115c22c83d30962077c2a9867517c63dbc30e865b0cc900f60b183a2802f42fc00b827706f2005c205803d0a9204fc31785b909ae14fc040811702d2071c1418505093604641bd83c709de11bc1e682a88233102c263842a822f0de42d08f0500121d0420581cb03f2045c00340818b4200f478285b90102072c1bc80090e82102c2d081f9051a045e1f98e0b024e0034131838081031684205803d002e152429f816903ce131c09f81df0552061421580671e0a0dec3418f6f0525005e277840b007a3c1408c81510c5e0a541e984ad0e82439c144808103d2146426b812d050e142c00b829708de019408b80f105250a5e32b90730745005e00b850508dd0a1e1bc90e70a32123c339852d0b360a1c00b9046852b1d0401e90e705120204191848f079a117426b84c7096604b4222428986f2057c8aa87cd10ce00344354081881600f4782862f07b20f5c192832309620dec1d3846b08ae439c28c848f01620a540968187010219d4335907281033ca4296403d88160a2401e90bf0c5e020414490bf0c5e14642d0872b21623edc26184b1025a240c8a58436851342fc28c840b0b4218bc09f82770082131c040872b21623edc02e837b07da077a040c081201e0c941ec427783aa07c2114c4051d0d089e2308651043619241c2864484370de43784129884204a478a41f986f20d120aac1d703ed03ae1b1800880ef0de420b403983ee))))) (q (q (q (ReplayFast.packedGroup 6 0x32d2023c02f099232c4648861b00fa138423d80470222019c0fe907080cf011c088847b03fa019c0238c75192232bc01784c91962186c03e80dd18ae070464181d3016a0f94178801707ad019e02381111922069423d82db0402329a023c02f099232c4657859d1922186c03e83dd0c8a037462b847b008e079464680671906153c0478083249e1d4c3b585270441023e017853902b5019e29c80470132156c033820704a500be648802f1956037423d8c57011e12dc0d190e704160952047c02f013a324465580dd18ae11ec656808f195e09540e3867f03ca32340b7820b1905071e02484ab039205ac20d409d995632b4654832d01d5023e648802f1956037462b81a5011e08fc63a408f992200bc65580dd21ce315a017ccad19220274017856b00fa193430c8c8d21ce32c465a8c570b0a033c04884f11952318429283cb0bca10641bf81b4805f02740178caf032e06943598cb324ba31a46e78235193900be0d282a1195a02742af81c70ade3244657861f00fa32d431b8cb1005e023c3da8759044100be6488caf005e315c0fb81fd0a1500be30f807d196a18dc65881e5016a323438083bd044200bc758456f89e232d22afc09d195e06940ea81f701621acc89e8cb2813b32b40d28c75013a08fc2cc452196f601f204ecc91176a2ecc2af856b00fa18646588cb5013a000c27885208abf32442af807d0ad718f465a455f98ae033c63086190cb632c2270c6391969132627084c918ea069411fc12d047e31a2264c4e103ca32d426486d70ade329a264c4c90c6a1a2c65a44c989c2324465584c900fa188465790e718ea157c1bf83af043a0ff43028ca88abf324465584c900fa18846578533231113866488c5709c207dc102850b819e3182270cc570cfa157c2b58c61040a142c64680570742024465485d909c115ae64880cf18ad157e316853306fe4622285c5330c5a4622270c1e70d8e3232264c6331969102631f8cb487df104c03e43df89ae00921e8c07d06720afa160c0b50ba5044e12e811303aa0b021bbc133026204b408281d507de1abc12d82c081b7343466b80db1d0d097612e804b025a09da197c5d51ac50c563388ce8826f04dc2f8425d8752138407785a2832703fc080813309c1062e0b5859882db05a42958034822b093c1114035862a05a401a8339054a1ab408a4035806a10d403e8303020210840b6855707fa31040c5824f1e7d062e3918f3e82db00d421a807d06060c5421082bf00fa157c0b685d507fa3a1c0cc8c4104ba08dc70d416d80fa0ff471b4035862a0404264842902d204cc1bf8d73067a3d641f6814f00a60cbc0c58fd70bee01f419c83fd1cfa36f46828e710ae215ac8cf803502d9062e285818b0c02064c1e883de865f132418a8f59029e35cc214816906fe14ac03e833906c20cbc0cb90d707fa2de46ce432f80fa0ce41fe8f3e862b0c540b4c169016a0ed20b4c5f302d21554204858300fa06ec1d841698be610240b4832f09fe133405a83b70b5e0ddc2fe82550aba157c30984350626072c2f481f68c2704cc860860782e600922fec2550b06181c15245ef83ee09542f4c2050551179e24584870625091e1da801900420ddc73c82468b07179c2c18409816a10241da45e78bee09521d8c951076238746e845e58c6e0f2c19445b39822305c3098c188b63005c03e45a38596162a2cfc41301d5113e27985e70915109e21384ad089e00a22cbc2030221141e24584c702a2125400684f3140e092434d40d181a2141a2c7c66b02e5163608c80088b0f05cc04945858c62360a2c0c5610c8201f22bac00901d607140a78fb087f70fcc1fd84148adf0aac2d145278bca1afc03b451382220ebc0f844e58286093c00444bf86aa01f2255c62107e60fec1f5807d016a298400b8a5c894b1684224416f8b3e05ba042c24f0109095612a864300f9128625081de834f12940ef4171834e146a071c0a7016202b40b880e2893f49e403e4495898e1b9c244c4130cbd11d606a865e864f1a4c26d8326887f12ac2378425087d11ce021830e87b319ac1ec84638bfa01f220ec52b00f9106e05a8004827b04f4012427b8d260b4c23981810ca609ea204c1770b31101e33583d887870434014814320b502ae335800880fb0f0c055866500f909ae1358657046102ae0a880aa85cf0ddc2b7407d81560544289807d05ce0f0e05583c302a20ce2200c4c1126d0f06231906881ef11d407b416f8c3e05ba08ac4d70bdd017e08a805e86df058424f419f89ca067a03bc07704350b9625c82e4865f128c19740af815e288a11dc52704750d9e1e0845086530ca420d431386520c4a187c329061d0d86194859680130d9c004435d86c200221adc40100110d662048008869b0d34004434f869e0022181c30300110c16182800886a30d440044347868e00221a1c34300110d061a08008867f0cfc00443558b1a00221a9c58500110d2e2c08008860f0c1c00443498b0e002219ac34900110c861ae8008863f0d54004431d86b60022158c34b00110a261ac800883970d4c004414f891200220a1c3210011046618f8008813f1a3c04f405180ba0142060c5150b6502ae13e80c1015601f425f8ef702ce19bc08387a5143220447a140c18286030408c82a5103104660a184df0c39030603e82890156041c31380088157) (ReplayFast.packedGroup 6 0x176c210853d011a0b041ac9075025502ce05982ab07520adc161858b003202f404682b1012e12bc357811103e20854108870700920944078856481bb0da431440b3803202f4088853d061901a600c808d069a0d3c3e6808d069a0d3c00c80b3003202341a782b1067e0d345d484b700d20a1205ec0b5074207d2059cba718262f6c0d48bae8153108488581a0812b1b7c28484b909ce1eec3c882e5071a29a45718a6a811b023407e8701012a02a41c3808f0a323dcc01280b303d902a604680fd0e02025400c85990a7a18f4002804304ea032401240a58996077c051c11300490256046801905c6099a046c08d0a7a0e84002808f098e01340ef408f8092106a046c01905c616640248005061e1504243812d1e15020e1b68843081a0e3203dc3530b1901be2c6816280ab40f4027c2bf00f900660bb804f0a8a04a442080231f62001400c90e700aa0d5403786490b020d640ad808e80df05dc2a2804f0046001402a8355003202b48738fb1029e2104094807b010601bc19f815d004a04340a6868702e501be1aa80ad21ce053c0ae8255004a01bc086814d06fa1a1c2c7408389ae104c00b808f04a901ee0bb8545009e008c002805506aa0064056807b02a2104c00b808d019501ee0bb8545009e008c0028055003202b47d8814f108204a40ae807b067e0094096817305de489a03dc35521ce09541e7806f86aa09540ad812d0006489c368822680ab01ec19c807b00de01f400c90e70046158402f912500a9017e267805f0a19015603d806f00fa0064873802300aa0254015808300be463c74140958c3e188473e8d2b231e034c668405580f601f400c81e521ce008c06b8e051b7e345402f80951bf62f5c8c784190e9e326c1de870f00aa04f405e40839a5a034c669407b80de01f400c80ad21ce008c7d88545009e00140a7884102ee0574041918f00f60d0c19784f3064e0a92041c4d700de006487380231f6215140278005029e2104094815d0146095404180090cd6078a051c1290a8a013c42080231f62001400c90e700fa01bc11684f109ae1584047c12d03c641d4913406f80fa006405690e70a8a013c0118005108204a41a68a6f00de02a41529231076101be03e8339053638dc02fc3f907fe0a8420a40198a8a013c011800502ee0064037805f06aa0d3419c807d2312023c6208c1f0c36314202fc06f0032008c8ca815d009e15144208fb102ee04a4051805f01ba46244248213030208c41768f36814701bc00c8023232a0574027854510823ec402f800502ee056c08a81df005204dc05284b102d2463c0514169829e0aa40d784fd0c5e18aa09bc137004904560c1808d08ee03762f88024814718f401280a1834609d2037c0190046135c037808f8a8a013c002884102ee04a41aa8f3680df135c00c815d009e151442080231f62017c002814f02ee04a40378413091218bc04681df0052023c25880a109fa06bc154408f80461c0c2a2804f1082001424480190c5e104c2a48fb109ae053c0bb815d011e0c441a180a303124aec2d5845302e208dc70680dd19d5028e2a484d70861023e2c68430811b050c03d81830ae901be26b8f3680cf136c05182910ad9017e07f81de8033023c0118fb10a8a013c002814f108205dc0ae81f7022a006400d814302da01f40b4806705520234278856103fe017c037406789ae01f40118fb10a8a013c002814f025205743a481d9008e02a403341698032006c0b4416d86aa0024209816983be00940d183c2822b07dc0118fb10a8a013c420815d0665023e0118fb10a8a013c002884102ee057403d83988047008c2d7403589e209d2011c0231fde0c0c21a85a1003215140278841025205740ad816d02a204340c9814b006a0e5419484b3064a23f4047846e806b168403e80231fde0c0c1fe84350a8a013c420812902ba00d41b98375073605a408a807d0d0a0bdc7418ed318e20f8c7424035816a0574154824f006a05520b6c5a100463fbc0ad8435016a151402788410252057401280fd09e605b40d281c102aa1d2415441c18b42008c2a2812902ba0dd4023874904450696279815d00c605541ba804682ab02d475081c1096503f61d080ae811f195404740af816a07540fb4023809e02d42a2884102ba077c07e831307da055405a824703ce02bc2a881a3004a135c0b680228347051c0d2415582ba013c05a85451082077c07e831307da0e840aa416f85ae0a6207ec0b5009e151442081df06063d242d080fd01aa0d3c0128339034a09d207ec15b009e02d42a2884103be0c0c7a485a101fa15440b78f6f0b9604a40d183aa8383195427441a3809e15140ae81a3055106960a5825c83470c0c420867501b6179c0a884750346032c15283411d5e410a06dc07d0672036a0d1c07d0b1a002417a866b054a0c020b7c07d02ee1514094815d037a072c1a1815b075611bc32a808f05ee1a320adc4dd07bd03f602780b50a8a21040ae81df0606168403e810302ee056c0b781bd035e03f4197416f80fa17bc53781f7055208141d840db8cea3cfc06d8315043e171a0adc169076e0dd42e6409d86b201f2047cecb0aba0a9a041c58d0012095417a866b0781019e1028560808f0bdc152402f992200bc2648cb1008e32ac0338caf0c2a102403e4067808e32ac65a84f1005e011c655863b0672)) (q (ReplayFast.packedGroup 6 0x20629585990b2606f4059406f8a56010a036c4a3095a0eca035c48b06b9010e02183b480cb155c2c840438032166201bc4cd016a15440ed4017849e1c8a00ac593063d003e0468019002e003c00a8043010e1f3200ac00f002e065c00c81f3002a00dc0c78065028a12da032c00f002e065c00a801903e600dc0c8807e806f143c0cb808d022a00645f787cd0fba3f5c2e080370ace021408c40378d2a051200ac00f002e065c00c80150fba051400c800f002e00543e6808d022a07cc2e68425006e07c4032821700ba027a032c019001e005c3ee87cd17de023412a811505a60374017c1d1000a00ba01bc019001e005c3ee87cd17de023412a8115075e176c0f48005042200be0a783430a990056046800f04aa005c0cb8115003207cc0af82a7002a11a4347925317d620dc27a40158032023400b800f002a00bc03e811503e6057c1538425032e0f442f3806d006e04a4346403783f609bc12f851308de12dc0028342805f01f40cb84d708ca308c288825f028900560468115003207cc0af82a7001e095400b81970c8e14ac0e88005029e00bc2828014805f11a43478beb00110056046800f04aa14ac00a811503a200140a7801903e6057c1538425002e065c237806d068612dc12f82590b150056046811503a200140a7801903e6057c1538425001e005c0cb846708d611b4035806d001209bc390810f03e202242bb400f802e065c0468115003207cc007801500ca38bc0e88005084200dc017815f054e01bc040846706e2116c6c481d7238a0442040c421032e1dfc26d8bdf028a096410d851680df073432b864f028a04ba017c19706820d4400c81f317560f1460684610222075c017868508dd00be1e38197028a14a40174037802a023408a8065000a38bc01b4065802e065c00c80650bf60d82032c019002e065c046811500ca17ec2c84065863e00de00c800f002e156c1a58339078900560078017032e023408a8019002a012402180870b3203b41e28639006d003e00c808d002e065c099800f09ae0454032855b0ab2155c04085130b42131413f81d700fa0d8423a86590b3208742d9806f017d02060328017011a045400c808f012a0d2c31c80810009025600c801700ca38bc2ad809500f902fe0ea8212812b065c10e857d0419023e717844c80cb00640468017032e04542c88d350b42019439481d1010e0f12032c017032e023408a80190b2218e4054400f802e065c0468115001e143c00a813f08c240a419d80f1181a1222007c017032e023408a801903e6023c04a80650ab60a9c2c886e7001d02561b085a1000901960468115002e065c00c81f3011e179c18f834100ca02541cf86e700fa02fc06840f1875a130c0e840d18222144c8b840bf85a602fc0a283b0812b129c36984f280cb023408a85e7003207cc17b8211042e07ac39381d70962019408683d30195023e00c81f305ee0124021859901da0ae48898361060901be02485e70b0d013e323804e80ab21040ef4045890e009200bc0450b760b2c02280170032023408a81f300aa03b402480b503a1015600c809502c2023408a8043230e210418981d104aa17040e58343016a14ac02a84d709e6011c2378f4903bd015612a80550532136c36983aa802f01140468115003207cc2e284cb00de034405a808f1c5e053c12a8bfb03d2084c8e080cb002e0092068c01904ed01be07680b5011a045402280d1011e04b457e814f003207cc2be80250e52075408885d30c7201bc1d140ed811a00642cc80bf03e10346265808d022a00640f981c501a204440f88513011e053c1aa8bfa81a3132c00c8421011a04540f98161040213d405a808f080e0d4c153812d02b62bf43288f66817f07a424e4045811a045400c81f3010e01140fd81110a26001405f91c1063e174c323801903e607ec289808d010e00141a18095029e10840f8815f0b8a21041f6801f01fa08ac1d1816301e2158c1b186a7043502fe00c808d010e01140fd8095022a144c002814f03e207cc05f85c5025a2bf4068855b0b190346210815f054e03440b1864f031a0bb403640d182be0fb400f8195021e09a407940bf840e023400c8087022a07ec2898005080e0254210815f03e606140c182a70b8a21041f680bf01fa19440b182ed0965021e024804303e207f427a4045810e023408a8841008a077c00c81f103fa16640468115108217140af8137030a060c1f68029084e0c4c91f80ed073603440ad8343039605542374137803207c40fe808d17620342022c12d011a045405a8019010e07cc57e8137030a011209bc0b5011a045457e81d1011e053c043801903e604dc022c163008904de2ad8bb10b19037632c8054810f021c155815f0032044c2d784dd011a04540f981d5056e04140888095042a03f42e984af0d5e051c2198564810f04dc0c7818501ba021a09bc15f011a045415582f3020904a617b85ec822b14f429b825481bb09f406e408d811a0064054c1d502210236046806901aa104c26384d70e0e14f421085db015103f657e81de817b02f47e240cd9a2231fc0668ce0817b132c0d181de8167086c2c0406983aa01a204ac1110bb607c2034c019011a0d341a7860b003207c4088853d017a01a40968afc80d3006408885b903e207cc05980bd00d20f7417c80fd09ba136c26c809481fb) (ReplayFast.packedGroup 6 0x19740908045050e127c131404182a20fbc01f826d09f6010413186a3045e01d424190670bba3e7405c83dd098e0a5c01b848723b601e414383231e620aac81d811b103d01060a8822f00ea127c14b91db050d00fe00383ef02a2137c3cf8719007e01041f8403f80861e6c3c483ef0632131c0a885b1045e098c24180750822022c19b828305f2108424391cf007e436a021c79b0f121edc1f7831902a2010c117848300ea104419b828305f2121c86d865d008b20ac14b4043800e1e7c35f8151026e1c64020c075023a425c07a80a7027500fe00380670d5a3cb486781aa806f001c21b8283097a0bec07b8273085900d6003831904ca0ab408586f9130100a60038049061e00142a0875c804f07240e180610e45008e1c581ac803b001c6ab401b82aa0ba408f8322802b005414a4017879a09242054015800e105495f8174800f01bc05a8015002e00a400c801d07fa006c00380e501b21a0a00dc01d005202d401180170032009c02583b50a3a01b401b801a803b00a405a8023002e006401383b50a3a178c036833d02ba00dc26b806f002a162424580eb003a0fb47b786b080371c8c00d8035090e040a01ac02309ae01bc00b801d218100a60ea86988047009401f800f003200d40a88029004610742cb403f806a02d400b83b5083a054402082d70226009a01ac0b5006a011400b80190bc602da01ac0b501020b9c2d78035007e010c1b781f08087005400b804e806b02d413a4029814616ba011c6d700810056057841d006a196400a80430051005601a86590a6602d40118047010a06fc00a4047816a04fc00b8023067a009c0368025010209d40df859306420cd401f806502e500d60478023006a107402a837909b614cc2668017016a00dc007813f008e0cf41d9802700da0dcc03e408f804600d40a281bb06f2005c05a81f1040a088a02ac5330046015405a808f037607bc0f8408f80aa10742aa808e80ab107429980550a2a059409f4055883a14cc266801700aa12c43558165001e0eca02ac5330aa20e7a01ac06f0a66008c00b80db006a11ac07681bf01820d741818305075e3d2402a40ed8a66043c0b2802301b600d4130801722de386400785e281b71a4c06d814b22de122c16980ec81b7008c00b81bf0182122c0a780b501b50306299814d0aaa33d201ac69309b614cc01a843f0ab2053201ac533002e03bc22e85590cd60d0419a833d0e96136c2998023002e06ec09982f505a6166c0a88141018200d411140ef8d26136c299843e8127382406b86b31c0902060d185ae8087005c26684f308ae11d41fe8151016a010c299814d0aaa19ec0088f3e8053005c05a84cd08ea0ff4014407d816a005c27a81a30b9213bc0494023804601be00b80b500dd008e011855503aa01f41fe8017010213641b986030cd60f5415b83a907c210c2040c1d500460fa42aa8017006e0202011c1d5002e02d400783b5004607c2022c0170032079c1da40299bf634140678d28804713340ef801702ba079c011804b076601b42f1833d0952025c0d590d701de0aa4014826b03461d240228f6e80fb005c13e80571c6d005e05a8016803b183c00e40358c1e00d2037c06f00f901963078064808f183c02340db8c1e036a0b2c60f0581058e3078bfa82c3183c133415f8a0e01f20adc49500f90556252807c82a70ddc03e414d8c1e31c20a5c60f06c1051e1a4807c8273167c03e41378d2e01f201ec03d00f904a630783da82471a6c03e40398c1e00e208cc60f05350036006807c822b096c03e410f8c1e39d207ec60f036d03c6091807c81db183c2f540dd8c1e140a06ac60f1e6d0346247807c819b183c95e40bf903601f2059c60f20ad028641f807c813f183c42440958c1e3912048c60f10b1023e307878081171b9c03e40898c7a01f2043c5f900f90206307860c80af183c15240418c1e0a62010cd4b02f5007600e8047049d005e04084f10102035401085930a6204fc20181510022168426b808f09da07540fb80570a3a01040de81b90e46005c26982f70aba169a008c05d0e46004406540358196152c04940218042075402b40218b5e012c04084ed01aa168426b808d0042054c25680350a7231c4880902721b63d2201ac02103ee020427885a100fa147c2b040218102054420180870036008406580350101021e04084d702720e9428e804b011a05f408140818b5e021c040840f004a056c08981490116022414483470122023c040840f012a021c2d7802502b6044c0a4808b099a02241448347063a024403e835b08de07dc28e83a5062208f471e409185321b5409c846e811309d4207816e810f025404385af010207d401281130116024404480cc8123103c046837f063a0ce46cc8ce11ada367c0488525036902562d78081081e1334012815b0226022c16b8203012a0a6413a831d0b01021e01280870b5e044c04584dd099a198c04ac397012a022616b8688810f059402b4081899a0234040832906e60ee428e80250b5e044c0a58087007e1c8c00e832501121a2426c809500ae0c442e740958522023e5e08bcf019e3072044c3730db60c2c2128208810f1334046808106520dcc1dc80250b5e044c0a580850d121b4c36b85b4810b009405085ae81030094046852b0b5e166402581f7099a41e4089836f02960b5c040821b04e9))) (q (q (ReplayFast.packedGroup 6 0x3f6c3dc8041008a001c00d800d06560fdc01b8451082e03244048436808b0114011847f003612ec7ed87bd0f6e1eec2bf816707120f9c1a24045800e0104011847f003612ec7ed87bd1eda1eec3c8814f21b63c2c17c80f521f6105c007801901060e9a020c00d004a04cc02080438976006c011847f1fb61eec2bf804302ce0d12021c0071ffa02e400d800d23160cac011847f1fb61eec2bf87b9024a010c0228007080a4064093404582ce008a021c02308fe3f6c3de87b708963e4a020c00d029e436c785804d01fe00f62718024806f02741ec401b84fa006a016c00d043615f42978d5123a229b2013c00709ba04cc265842103be02c4056810d004e05ac91381e51b9e41d47d180f30256060c28084632381009e26581df015a02c40f9802d202200dc1c9803d004e3ca40a7835e806f1844808402d8266043424c4023800e008c35f800d043600dc238802d0022010416489810d460a841fb8f25033213e44ab857923161c040a74037808619a400380370086197486d80230d7e003410d802d0592260415083f700d20662021c007004600b402082c9130212ec7a18cc71ffd010600380230d0200b40cd900105c100de00380230d7e003410d802d0df619d460080370f761ef477c87b70af2039c02082e1070a0b241fb8af5202501062bc8f42806f001c0068c010c2e00b2011c02304fa0aba011c02304fa003410d8933108e005c16c4023800e008c13e8982804704cc01682190976008a01ac11301c6108a011c2a1005a3ffc3e2877707ee004416f80d703660aac046808904f2038c011802a805b00dc2658035005a003441e8011058e3ff408984d1239e1a4412581de807f001c16a859502261aa484d4037800e00344c7803512fa0ad401b899b018616dc33a898707ca17fa01bc007001a30044cc897d07060ad201ac011001a00d44cd86ad0b7900d600682b50d7e01dc16c402d800e0034238899912fa0ad40168383133500b622c800d0a59006e00685d6802f0b140ea83570d5e0452007c463001d0046012800d800e137c0a8800d07e206c4050848c801b004400b84df005a041c01a804106da09241f284c10036003454c803716260ab437c844315fe0c5c038878f03aa01ac00c8454806f004400b84df005a0104124801b001a241c01a8a9907ca02ec01b828d007e01cc53f401b802e054426f802d006a01041f28249002202ec0fc84911812077401b828d00ea01cc01f801a8083001c008802d020e00d405d85d1001a30242158417090a010420f403f8916005c01f4041800e00b400b80110ba200d40068a99091601c40398449007f01ec0c084bf03c207142a28138806f001c2d882c50d4a005c26384d7006e2f2c25986af01e213fc16281d501a20a8c1078609176100de16284c702a216c402e80cb02a61342008c035005a02ec00b81510b62056c04583eb00ea333c0088d28805b001c00b8151005a10dc4fe800d06ce056c04580750e52049c7bb849f139900b6263801702a200b414b8485006e13cc045803f04c500de01a81510916121c01b403f805a054414b803f1f9e0a0a01fc017098e00b40208151052e00d41f2803f051a1a8c260848518f6010c35a88110f6e0112021c151005a00fc00b82970082412c143803507ca0a34242849b0b72010c2c9807f00c644fc2ee85212382051c24940438b7200b4020803f02a2005c14b80350d0212141f280430ad21a7c25f4043852e12144e78254808305443348296807f00b40a88017052e00d4351868107ca0db4038807500e6122c19184bf001204e418b8041153500b601a83e506da005c0a8800d014200b424584c1007e01c403989b3097e002409c831705f20064041878f024a0efc020c5dd001d00fe00680a102a2286c34e800d01420544016848b1436218c334904b13b2001c01a83e5002e131c0a885b109ae0a34162803f0d4a014402e8d8701961abc0eb8114807f001c2d884d7058a1a946c386af01e2054c1af402d898e005c0a8800d0142286c01a83e500ea00fc01684ef01f2283c08d80790f3626cc7ce90670172177492d402d800e1ca46678a0f08e600b201ac007002e05442d884df006a01041e689f7001a057c50383f300ea022c3948ccf140211cc76440418b620104205800d0246011a020c0070b62137c1248445001a02841b34035800e05442d884df122e13544bc4017806a005c00681510b62010c503808b1e5a005c2d88035008605440068041140d010e00b800d006a137c0218249024616c4023c0bf1721010e0038035002e00342d880a116e900d60038151006a010c00b800d008e27fa021c035002e00340a880431242011e045849f05b1010e02183ef00ea005c1ee84c7008e121c08d87710f363e74833808d017217748e7810101fe0a8416e82ab0aed011e01a8017001a0fbc0a8842f141e022c33a92b30542039a021c3ef00ea005c01a800d02a200fc020c08b05b100fe50d89d90212412c25a865d05f20bec6b98a0e806b0fbc18c8017001a137c05d80350ae6092454c879f0e663b744d0849f12ad00d60038017001a0fbc2e8803f006a127c4a6403f95320fba00bc00707de05442d88017086e111454c82e0802f16c401f84df02a2005a01fc3ef02a200fc136822f090601d414b80370082121c402878d066e0be48e790db01ea) (ReplayFast.packedGroup 6 0x368a00bc0030002001402280171cee0a041208d98802f000c0028017025a08e200bc0030002004c0028045005200cc02581e9014e01c411d803b02ae1cd439e873f01d20eec32587b500a60bf417f801d025a08ac147803d039e492407087130e3210043fa86690062005a029c1570e6a00ec0f480b1025a08ac391805300ba00f40ce8330807b16940bc403381ae38241208d74805300040228005000600a47008e091be6326c3368d750a4600ec0d49197048a1cf439f8d3f0c961ed4096803303e2151c28f8e068053000c014803d0041011629e808d00aa013a01ec003007a335c63f8241026900f602680d3007a01146888d2f025a09146874045841607142be403d9d2a368c122812d1abd00a60f88021009a09d410283c880433a3c0bd82411b3d00160008003000a0084700853f21ce0c4468380d919a100160018013003200148738e930126008c02482290022171a002c003000200a429f80550622024401e80d71c12307400282431a7d00f602683c88053067c049857d037203642e14013800600042dc8021008a024a008d0db1ae6028c0a74001800600042dc80a9012606ec86b90030b8603640cf4005826201da000c00300023a4c073806900c601b429985ad0b520042000c003000a01a4031806d0a6616b42d48001002304cc149809704ae3a6411885a5002606ec1454005805609041218da10aa63572001c133000614d40308675204e23fc7d18edf20ea132c008809f0376053c04e811121fa026c00284d70baa0f1c237866b0101001633a80030a6a409c04f814f099600440dd809d21fa0184088809b1dbe23fc099812d010a0d043034003800a131c26b80030afa00f4005802902ba150c33c90750cea3e8c2ea8039090e3b8c8a9827a807b00a400188f500c23e8c01c8275040a1602014c0030139001600180050846069c2508d870ce90016099867501fe040401e85d4800704b433a80610052003c00180a3011a0012014c4d7098e04cc33a85d50cc21084243843d21fa194c327865100523a7404683c709ca061a055c53b00ae108403b40918122307a04cc52f02b1017e04c805d02a2032a019c2ff0cce15ea003c08d00b2017c00381ff1b59001e019800680bf023402c81e919d101660f4804b019e34040ab873501d2297c0ff8ce2800f01640ce4003800e017c00140a58006001c0b140a3800e058400140a1889e000a04fc14d000502760018007025100e600380390005025608c80028123177c001408f8d82000a045c00704490226003843a810f001c1f8408581fa000a041c0070bea000a040c007025501fe3ca800280fb0c24001407b8006001c06e4079800e174203bc003000e0352039c447000501be753800280db001c066800280d71cbc00140698006001c05940679d8a000a032c0070d75018e003809f0005018600180070129015e0038091000501560018007234d014684c8002809b1864001404b843a000a024c21f0005011e2f08002808b187c00140438b7e000a020c00708a100fe0038444806f001c093402f800e10da016c0070855009e0038416804b001c20a40238c46000a00fc3f5000500761fc800280370ffc00140178c4a000a008c74b0005003e2e48002801b001c170400b80ae000a004c27d00060ffc1fc8009000e175c20a400980060ff41ee84c70916015c2794003801a000c0124005829e473a001c0070036002c00183f70856002400683fb029e008c002865d0976490c71680f5082e0d7c163831a8007001c0048023001611fc002865d0036407c3de87b7000610ac4158f8f205a1144854800f082d000e011800b203e1ef43db87bb0f220024265842109ba001432e84b90022490c07a8f8f03be42a4053814f06be473c83a82f9071e000a008c007001612e4011901f0f763be400484cb0842001432e801b002210e40fc86a30d6a07542d185b91b9e0442008c009026600340088ffd058e068c06280a50d22007a008c0230016407c3de8f6d003607740848f531fda42a41748071097e053c04e80aa8017006c006801500160dec00880c7002e001c26584210872117c35682cf010e0acc3724017800e001432e800d003605d40118ec30ff63be43fc8f3d082a130400a811720462d641558113014a009c016401180360034005837b002a12041638ffd022602f434880b10be1003e0a7803e801710a4004c675000b006c0068011000a05fc00d800d002200242758481002d002600d800d0022008c002876506f5001600d800d0022120401184cb000a01c403a8073029e13ac7858f59097e03fc04680090286007c01281a304e1001600d800d0022008c00780f5000a436c2388175002a19a408981210556031c38b82d5022d00160078101000a006c0068011002a001c00c808d060e10d407f8101084213740898149001604bc119802f0ba9002e003801b001a09ac237866b06860cac0054005800e001400e8007001a006c1fd808d051a04b40c58592801f001c265801b001a004420a84c108823c2c17c8471029e077c0538787001e0e72008c011004600dc03a801b08fe12ec7ed87bd1eda41341b28fc905d60e0407a82f920490046003801b004600dc03a800d07f611fc25d8fdb0f8a1c6402080e1014e0044168811303be132c0214041801a02e47fe8024806f09f4011847f0976)) (q (ReplayFast.packedGroup 4 0xa8400480010a350016002800702a200ba003c27d00820014351800d00120104263802d00161a04039848b09e608b401f804700de01ac7c59048800b009400d84bb005a003c23e8f450f721eec3de8f3d1df21edc334902d00a2009c7968078800700140018001008600740078e43002a13740078e37011a001c26580ab0021001e0ba800f06f6015c27b4003827a000a002c001001e0e42001c003000a001c260801f1e8a1eec77c80430d6a1a842de40078cd2000a002c4c1003e000c7a287bd0f6e1eec77c87b91e7a11f403384c104fa098c33480508007000c14b827d14360a8404740038002003c00f84c10266000c02485bd059600d2001c01f0982010c00187bb1df216f416586a102261ad432e80988007407c164400180060a84000800f09e2012400481b2800700040078005090e000c3ae8d73098e0064096807a800b137c0a880870b8e001401b834504920a0a002c08b053a03ec23c87ab02a213ec7e78f55052d00060028013000600041b5802a8003001400b81f1000600040228033000e013c01080231b3a01641028d288043002473e4007800600040028021000a005c0f88003006601340148ce11a16001c1028cde8053000c0028033009a005c0678029057a344412080de8053000c002801703e2081474a824d0482) (q (ReplayFast.packedGroup 3 0x34b40ea8ecb00be00e2002c00100221afc005800d02a2004c0048869000a02340ea805b03ed004e02180008023000400686bf00160074263815109e63a0c394848b01061adc002400d80121afc005800d02a200142dc829e801f00040a8811f00fe0f32006c063098e121c394922d00ca19cc00840098002131c0a886bf001201d400580a100860034276808d19a60bec00280111f460292004c00100120544007822d00861a8c205807d05760012007c4c70d7e002c050400d89e2023466240098002131c0a886bf0d02047c00580a100fe0f34039822c800f000c000400580020d1408f8282800300141508095000a) (ReplayFast.packedGroup 2 0x801d00060a840018005009206ca002c003000e13c424b40038012001c26f8003000a022435681048013001c26f8003000a0b34044400582a2001a001c003000e137c0a88086800700040018009098e054426b86bf001600340088013189a0014116800f052e102c02380bb1d22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32032 : (runProg 6 (evenMask 217) (s32032,get4 s32032 0) p32032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h29 h62 h64 h76 h78 h80 h87 h88 h90 h93 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s32032 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1188 87),Z5292,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2076,Z6430,Z2076,Z2076⟩,⟨(R u87 Z2828 87),(R (R Z7681 u64 64) u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4358 u22 22) u124 124),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5444 u22 22),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2250 43),(R Z6794 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3005 43),Z7838,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4712 u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1756,Z5693,Z1756,Z1756⟩,⟨(R u113 Z2507 113),(R Z7021 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3326⟩,⟨⟨(R u87 Z967 87),(R (R Z5033 u76 76) u124 124),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1949,(R Z5829 u124 124),Z1949,Z1949⟩,⟨Z2660,(R Z7444 u28 28),Z2660,Z2660⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5318 u22 22),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6532 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2856,(R Z7735 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z233 65),Z4564,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z5473 u22 22),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 Z2313 109),Z6833,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3105⟩,⟨⟨(R Z589 u28 28),(R Z4936 u76 76),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u107 Z1819 107),Z5760,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),Z7146,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3434⟩,⟨⟨Z996,(R (R Z5055 u76 76) u124 124),Z996,Z996⟩,⟨Z1981,Z5865,Z1981,Z1981⟩,⟨(R u49 Z2692 49),(R Z7485 u64 64),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4104 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z1325 26),Z5373,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2206,(R Z6672 u64 64),Z2206,Z2206⟩,⟨(R Z2888 u88 88),(R Z7764 u28 28),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u87 Z342 87),Z4617,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1605,(R (R Z5491 u22 22) u124 124),Z1605,Z1605⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6857,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3226⟩,⟨⟨(R Z747 u16 16),(R (R Z4961 u22 22) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1866,Z5779,Z1866,Z1866⟩,⟨(R u113 Z2556 113),(R Z7238 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3498⟩,⟨⟨(R Z1036 u88 88),(R Z5217 u22 22),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2018,(R Z6098 u64 64),Z2018,Z2018⟩,⟨(R u62 Z2751 62),Z7601,(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4244 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1392,Z5392,Z1392,Z1392⟩,⟨(R u107 Z2234 107),(R Z6738 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2949,(R Z7790 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4659,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5667,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R Z2456 u64 64),(R Z6945 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3261⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5015 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1885,(R Z5804 u124 124),Z1885,Z1885⟩,⟨(R u113 Z2614 113),(R Z7292 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3569⟩,⟨⟨(R u93 (R u87 Z1083 87) 93),Z5271,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2051,Z6314,Z2051,Z2051⟩,⟨Z2795,(R Z7654 u88 88),Z2795,Z2795⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1192 87),Z5298,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2081,(R Z6446 u64 64),Z2081,Z2081⟩,⟨(R u87 Z2832 87),(R (R Z7687 u64 64) u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4366 u22 22),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(R Z5449 u22 22),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2270 107),Z6801,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3016 43),Z7843,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4728 u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1772,Z5698,Z1772,Z1772⟩,⟨(R u113 Z2511 113),(R Z7033 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3375⟩,⟨⟨Z971,(R Z5038 u76 76),Z971,Z971⟩,⟨Z1959,Z5842,Z1959,Z1959⟩,⟨Z2667,(R (R Z7452 u28 28) u64 64),Z2667,Z2667⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4061 u22 22) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1292 93),(R Z5322 u22 22),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2155,(R (R Z6566 u28 28) u64 64),Z2155,Z2155⟩,⟨(R Z2865 u64 64),(R Z7742 u28 28),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u8 Z251 8),Z4576,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u78 Z1559 78),(R Z5477 u22 22),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2319 109),(R Z6841 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u45 Z633 45),(R Z4943 u76 76),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1837,Z5764,Z1837,Z1837⟩,⟨(R u49 Z2527 49),(R Z7162 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3445⟩,⟨⟨Z1005,Z5199,Z1005,Z1005⟩,⟨Z1985,Z5972,Z1985,Z1985⟩,⟨(R u113 Z2712 113),(R Z7503 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4120 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u26 Z1331 26) u28 28),Z5377,(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨(R u43 Z2221 43),(R Z6688 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2892 u88 88),Z7770,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u87 Z346 87),Z4632,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u93 Z1611 93),(R (R Z5496 u22 22) u124 124),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 Z2360 109),Z6870,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 Z756 80),(R Z4992 u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1873,Z5785,Z1873,Z1873⟩,⟨(R u49 Z2577 49),(R Z7247 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3517⟩,⟨⟨(R Z1041 u88 88),Z5248,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2025,Z6134,Z2025,Z2025⟩,⟨Z2770,(R Z7632 u64 64),Z2770,Z2770⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4304 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1397,(R Z5400 u124 124),Z1397,Z1397⟩,⟨(R u107 Z2238 107),(R Z6754 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 (R u26 Z2959 26) 62),(R Z7795 u64 64),(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨(R u1 Z414 1),Z4677,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u80 Z1663 80),Z5672,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6981 u64 64) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3299⟩,⟨⟨Z921,(R Z5020 u76 76),Z921,Z921⟩,⟨Z1889,(R Z5811 u124 124),Z1889,Z1889⟩,⟨Z2628,Z7406,Z2628,Z2628⟩,Z3609⟩,⟨⟨Z1131,Z5276,Z1131,Z1131⟩,⟨Z2055,Z6350,Z2055,Z2055⟩,⟨(R Z2811 u23 23),(R Z7658 u88 88),(R Z2811 u23 23),(R Z2811 u23 23)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5303,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2089,(R Z6470 u88 88),Z2089,Z2089⟩,⟨Z2841,(R Z7695 u28 28),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z200 1),Z4479,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1507 93),(R Z5464 u22 22),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2300 45),(R (R Z6819 u28 28) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3042 107),(R Z7850 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4927 u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1780,Z5704,Z1780,Z1780⟩,⟨(R u113 Z2515 113),(R Z7081 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3392⟩,⟨⟨(R u87 Z981 87),(R Z5043 u76 76),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1967,(R Z5851 u124 124),Z1967,Z1967⟩,⟨(R Z2676 u124 124),Z7458,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4075 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1304 u90 90),Z5353,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2178,Z6588,Z2178,Z2178⟩,⟨Z2869,(R Z7755 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z290 78),Z4588,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1582,(R Z5482 u22 22),Z1582,Z1582⟩,⟨(R u109 Z2325 109),(R Z6845 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4949 u76 76) u124 124),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1853,Z5769,Z1853,Z1853⟩,⟨(R u49 Z2532 49),Z7191,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3465⟩,⟨⟨Z1019,(R Z5205 u124 124),Z1019,Z1019⟩,⟨Z1990,(R Z5984 u88 88),Z1990,Z1990⟩,⟨(R u113 Z2719 113),Z7533,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3719⟩⟩,⟨⟨⟨Z87,Z4216,Z87,Z87⟩,⟨(R Z1383 u28 28),Z5382,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2225 43),(R Z6708 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2924 113),Z7778,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4637 u124 124),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u87 Z1615 87),(R Z5502 u22 22),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6877 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3239⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4996 u76 76),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1877,(R Z5793 u124 124),Z1877,Z1877⟩,⟨(R u49 Z2590 49),(R (R Z7256 u28 28) u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3525⟩,⟨⟨(R (R Z1067 u22 22) u29 29),Z5252,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2041,Z6182,Z2041,Z2041⟩,⟨Z2779,(R (R Z7646 u28 28) u88 88),Z2779,Z2779⟩,Z3793⟩⟩,⟨⟨⟨Z141,(R Z4337 u22 22),Z141,Z141⟩,⟨Z1407,(R Z5405 u124 124),Z1407,Z1407⟩,⟨Z2242,(R Z6781 u88 88),Z2242,Z2242⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7822 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4683 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5677 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u80 Z2481 80),(R Z6999 u28 28),(R u80 Z2481 80),(R u80 Z2481 80)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R Z931 u90 90),(R Z5024 u76 76),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u45 Z1904 45),Z5818,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2647,(R Z7425 u88 88),Z2647,Z2647⟩,Z3616⟩,⟨⟨(R Z1142 u88 88),Z5281,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2060,Z6386,Z2060,Z2060⟩,⟨(R u87 Z2817 87),(R Z7668 u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u8 Z1218 8),Z5309,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2099 u72 72),(R Z6482 u88 88),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2847,Z7719,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z221 65),(R Z4504 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 (R Z1516 u77 77) 93),(R Z5468 u22 22),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u45 Z2309 45),(R Z6824 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z567,(R Z4931 u76 76),Z567,Z567⟩,⟨(R u43 Z1789 43),Z5755,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),(R Z7135 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3399⟩,⟨⟨Z990,(R (R Z5048 u76 76) u124 124),Z990,Z990⟩,⟨Z1973,(R Z5857 u124 124),Z1973,Z1973⟩,⟨(R Z2680 u124 124),(R Z7473 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4096 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1315 26),Z5358,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2201,(R Z6598 u64 64),Z2201,Z2201⟩,⟨Z2877,(R Z7759 u28 28),Z2877,Z2877⟩⟩,⟨⟨Z300,(R Z4609 u124 124),Z300,Z300⟩,⟨(R u93 Z1599 93),(R Z5487 u22 22),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 Z2331 45),Z6852,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R u62 Z3181 62) u64 64)⟩,⟨⟨(R u78 Z714 78),(R (R Z4957 u22 22) u76 76),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1861,Z5774,Z1861,Z1861⟩,⟨(R u113 Z2552 113),Z7200,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3491⟩,⟨⟨Z1029,(R Z5213 u22 22),Z1029,Z1029⟩,⟨Z1994,Z6008,Z1994,Z1994⟩,⟨Z2734,(R Z7538 u64 64),Z2734,Z2734⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4234,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1388,(R Z5387 u124 124),Z1388,Z1388⟩,⟨(R u107 Z2229 107),Z6723,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2937 113),Z7785,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u8 Z365 8),Z4648,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1625,Z5663,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6889 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3248⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5001 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1881,Z5798,Z1881,Z1881⟩,⟨(R u113 Z2604 113),(R Z7264 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3551⟩,⟨⟨(R u87 Z1072 87),Z5257,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2047,Z6298,Z2047,Z2047⟩,⟨(R Z2785 u126 126),(R (R Z7650 u28 28) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3800⟩⟩,⟨⟨⟨Z161,(R Z4348 u22 22),Z161,Z161⟩,⟨Z1411,Z5411,Z1411,Z1411⟩,⟨(R u43 Z2246 43),Z6787,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7833,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4698 u124 124),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1731,Z5683,Z1731,Z1731⟩,⟨(R u49 Z2495 49),(R Z7008 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3318⟩,⟨⟨Z936,(R Z5029 u76 76),Z936,Z936⟩,⟨(R u109 Z1930 109),Z5824,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2651,Z7435,Z2651,Z2651⟩,Z3620⟩,⟨⟨(R Z1147 u88 88),Z5286,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u8 Z2065 8),(R Z6410 u28 28),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2821,(R Z7675 u88 88),Z2821,Z2821⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1189 87),Z5293,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2077,Z6434,Z2077,Z2077⟩,⟨(R u87 Z2829 87),(R Z7682 u88 88),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4359 u22 22) u124 124),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R Z5446 u22 22),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u43 Z2251 43),(R Z6796 u28 28),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3007 43),(R Z7839 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4718,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1768,Z5694,Z1768,Z1768⟩,⟨(R u113 Z2508 113),Z7022,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3328⟩,⟨⟨(R u87 Z968 87),(R Z5035 u76 76),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1950,Z5831,Z1950,Z1950⟩,⟨Z2661,(R Z7448 u28 28),Z2661,Z2661⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1254,(R Z5319 u22 22),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6552 u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2859,(R Z7737 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),Z4568,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1547 93),(R Z5474 u22 22),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2314 109),Z6837,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4937 u22 22) u76 76),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u107 Z1827 107),Z5761,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),Z7158,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3436⟩,⟨⟨Z999,(R Z5193 u22 22),Z999,Z999⟩,⟨Z1982,(R Z5867 u124 124),Z1982,Z1982⟩,⟨(R u49 Z2694 49),(R Z7487 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4106 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1326 26),Z5374,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2212 43),Z6674,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2889 u88 88),(R (R Z7765 u28 28) u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u87 Z343 87),Z4618,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1607 87),(R Z5493 u22 22),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2356 109),Z6863,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3229⟩,⟨⟨(R Z748 u16 16),(R (R Z4962 u22 22) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1867,(R Z5780 u124 124),Z1867,Z1867⟩,⟨(R u113 Z2557 113),Z7239,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3500⟩,⟨⟨(R Z1037 u88 88),(R Z5218 u22 22),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2020,(R Z6100 u64 64),Z2020,Z2020⟩,⟨(R Z2757 u22 22),(R Z7604 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4250,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1393,Z5393,Z1393,Z1393⟩,⟨(R u107 Z2235 107),Z6740,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 (R u26 Z2953 26) 62),Z7791,(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4664 u124 124),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5668,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R Z2457 u16 16),(R Z6958 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3262⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5016 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1886,Z5806,Z1886,Z1886⟩,⟨(R u113 Z2616 113),(R Z7399 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3572⟩,⟨⟨Z1126,Z5272,Z1126,Z1126⟩,⟨Z2052,Z6330,Z2052,Z2052⟩,⟨Z2804,(R Z7655 u88 88),Z2804,Z2804⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z1193 87),Z5299,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2083,(R (R Z6454 u28 28) u88 88),Z2083,Z2083⟩,⟨(R u87 Z2833 87),(R Z7688 u28 28),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z194,(R Z4367 u22 22),Z194,Z194⟩,⟨(R u93 Z1494 93),(R Z5450 u22 22),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2273 107),(R Z6805 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3018 43),(R Z7845 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4921 u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1774,(R Z5699 u124 124),Z1774,Z1774⟩,⟨(R u113 Z2512 113),(R Z7035 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3378⟩,⟨⟨Z972,(R (R Z5039 u76 76) u124 124),Z972,Z972⟩,⟨Z1962,Z5843,Z1962,Z1962⟩,⟨Z2670,Z7453,Z2670,Z2670⟩,Z3656⟩⟩,⟨⟨⟨Z35,(R (R Z4063 u22 22) u76 76),Z35,Z35⟩,⟨(R u93 Z1293 93),(R Z5323 u22 22),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2175,Z6578,Z2175,Z2175⟩,⟨(R Z2866 u64 64),(R (R Z7747 u28 28) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4578 u124 124),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1572,(R (R Z5478 u22 22) u124 124),Z1572,Z1572⟩,⟨(R u109 Z2320 109),(R Z6842 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z639 u14 14) u29 29),(R Z4944 u76 76),(R (R Z639 u14 14) u29 29),(R (R Z639 u14 14) u29 29)⟩,⟨Z1840,(R Z5765 u124 124),Z1840,Z1840⟩,⟨(R u49 Z2528 49),(R Z7166 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3460⟩,⟨⟨Z1008,Z5200,Z1008,Z1008⟩,⟨Z1986,Z5976,Z1986,Z1986⟩,⟨(R u113 Z2713 113),(R Z7507 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4194 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1360,Z5378,Z1360,Z1360⟩,⟨(R u43 Z2222 43),Z6694,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2893,Z7774,Z2893,Z2893⟩⟩,⟨⟨(R Z348 u72 72),Z4633,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R Z5498 u22 22),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6871,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u80 Z758 80),(R Z4993 u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1874,(R Z5787 u124 124),Z1874,Z1874⟩,⟨(R u49 Z2579 49),(R Z7248 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3519⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z5249,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2032,Z6146,Z2032,Z2032⟩,⟨Z2772,(R (R Z7633 u28 28) u88 88),Z2772,Z2772⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4310,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1399,Z5402,Z1399,Z1399⟩,⟨(R u107 Z2239 107),Z6755,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u26 Z2962 26),(R Z7796 u64 64),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u1 Z417 1),Z4679,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u80 Z1667 80),Z5673,(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R u80 Z2476 80),(R Z6982 u28 28),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3310⟩,⟨⟨Z922,(R Z5021 u76 76),Z922,Z922⟩,⟨Z1890,Z5813,Z1890,Z1890⟩,⟨Z2640,(R Z7410 u64 64),Z2640,Z2640⟩,Z3613⟩,⟨⟨Z1138,Z5278,Z1138,Z1138⟩,⟨(R u8 Z2056 8),(R Z6356 u88 88),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2812 u23 23),(R (R Z7659 u64 64) u88 88),(R Z2812 u23 23),(R Z2812 u23 23)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5304 u124 124),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2092,(R Z6474 u88 88),Z2092,Z2092⟩,⟨Z2843,Z7697,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z201 1),Z4480,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1510 93),(R Z5465 u22 22),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2301 45),(R Z6820 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3044 107),(R Z7851 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4928 u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1781,(R Z5706 u124 124),Z1781,Z1781⟩,⟨(R u113 Z2516 113),(R Z7112 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3393⟩,⟨⟨Z982,(R (R Z5044 u76 76) u124 124),Z982,Z982⟩,⟨Z1968,Z5853,Z1968,Z1968⟩,⟨Z2677,Z7459,Z2677,Z2677⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4082 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1312 26),Z5354,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2195,Z6590,Z2195,Z2195⟩,⟨Z2871,(R Z7756 u28 28),Z2871,Z2871⟩⟩,⟨⟨(R u78 Z291 78),Z4602,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1591,(R Z5483 u22 22),Z1591,Z1591⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6846 u28 28),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R u62 Z3176 62)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4951 u76 76),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1856,Z5770,Z1856,Z1856⟩,⟨(R u113 Z2549 113),(R Z7192 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3467⟩,⟨⟨Z1023,Z5207,Z1023,Z1023⟩,⟨Z1991,(R Z5990 u28 28),Z1991,Z1991⟩,⟨(R u113 Z2720 113),Z7534,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3722⟩⟩,⟨⟨⟨Z88,Z4224,Z88,Z88⟩,⟨(R Z1384 u28 28),Z5384,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2226 107),Z6713,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2928 113),(R Z7781 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4639 u124 124),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u87 Z1616 87),(R (R Z5503 u22 22) u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6880 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3241⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4997 u76 76),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1878,Z5795,Z1878,Z1878⟩,⟨(R u49 Z2591 49),Z7257,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3545⟩,⟨⟨(R (R Z1068 u23 23) u29 29),Z5253,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2043,(R Z6186 u88 88),Z2043,Z2043⟩,⟨(R Z2781 u126 126),(R (R Z7647 u28 28) u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3794⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4338 u22 22),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1408,Z5407,Z1408,Z1408⟩,⟨(R u43 Z2243 43),Z6782,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7825,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4684 u124 124),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5679,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2482,(R (R Z7000 u28 28) u64 64),Z2482,Z2482⟩,(R Z3314 u126 126)⟩,⟨⟨Z932,(R Z5025 u76 76),Z932,Z932⟩,⟨(R u109 Z1918 109),Z5819,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2648,(R Z7429 u88 88),Z2648,Z2648⟩,Z3617⟩,⟨⟨(R Z1143 u88 88),(R Z5282 u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u8 Z2062 8),Z6394,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2818,(R (R Z7672 u64 64) u88 88),Z2818,Z2818⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1219,(R Z5311 u124 124),Z1219,Z1219⟩,⟨(R Z2100 u72 72),(R Z6486 u88 88),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2850,(R Z7722 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z226 65),Z4512,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 (R Z1517 u77 77) 93),(R Z5469 u22 22),(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u45 Z2310 45),(R (R Z6828 u64 64) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4932 u76 76),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u43 Z1792 43),Z5756,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2520 113),(R (R Z7136 u28 28) u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3417⟩,⟨⟨Z992,(R Z5050 u76 76),Z992,Z992⟩,⟨Z1975,Z5859,Z1975,Z1975⟩,⟨Z2681,Z7475,Z2681,Z2681⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4101 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1316 26),Z5359,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2202,(R Z6599 u64 64),Z2202,Z2202⟩,⟨Z2878,(R Z7761 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u8 Z309 8),(R Z4610 u124 124),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z5488 u22 22),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6853,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R (R u62 Z3182 62) u64 64)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4958 u22 22) u76 76),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1862,Z5775,Z1862,Z1862⟩,⟨(R u113 Z2553 113),(R Z7201 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3493⟩,⟨⟨Z1030,(R Z5214 u22 22),Z1030,Z1030⟩,⟨Z1995,Z6010,Z1995,Z1995⟩,⟨(R u62 Z2742 62),Z7540,(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4236,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1389,Z5389,Z1389,Z1389⟩,⟨(R u107 Z2230 107),Z6725,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2942,(R Z7786 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u8 Z366 8),Z4652,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1627,Z5664,Z1627,Z1627⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6893,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3252⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5012 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1882,(R Z5799 u124 124),Z1882,Z1882⟩,⟨(R u113 Z2605 113),Z7279,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3555⟩,⟨⟨(R u93 Z1076 93),Z5268,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2048,(R Z6302 u88 88),Z2048,Z2048⟩,⟨(R Z2786 u126 126),(R (R (R Z7651 u28 28) u64 64) u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3810⟩⟩,⟨⟨⟨Z177,(R Z4350 u22 22),Z177,Z177⟩,⟨Z1412,(R Z5412 u124 124),Z1412,Z1412⟩,⟨(R u43 Z2247 43),Z6788,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7834,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4700 u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1742,(R Z5684 u124 124),Z1742,Z1742⟩,⟨(R u49 Z2500 49),Z7010,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3320⟩,⟨⟨(R Z957 u23 23),(R Z5030 u76 76),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u109 Z1931 109),(R Z5825 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2652,Z7436,Z2652,Z2652⟩,Z3632⟩,⟨⟨(R u87 Z1185 87),Z5287,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u8 Z2067 8),Z6418,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2822 87),(R (R Z7677 u64 64) u88 88),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3864,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1190 87),(R Z5295 u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2078,Z6438,Z2078,Z2078⟩,⟨Z2830,(R (R Z7684 u64 64) u88 88),Z2830,Z2830⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4360 u22 22) u124 124),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R Z5447 u22 22),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨(R u43 Z2252 43),Z6797,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3009 43),(R Z7841 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z512,Z4720,Z512,Z512⟩,⟨Z1770,(R Z5695 u124 124),Z1770,Z1770⟩,⟨(R u113 Z2509 113),(R Z7026 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3339⟩,⟨⟨(R u87 Z969 87),(R Z5036 u76 76),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1955,Z5834,Z1955,Z1955⟩,⟨Z2664,(R Z7449 u28 28),Z2664,Z2664⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z1258 26),(R Z5320 u22 22),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6561 u28 28),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2861 u64 64),(R Z7739 u28 28),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z244 u77 77),Z4570,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 (R u78 Z1548 78) 93),(R Z5475 u22 22),(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u109 Z2315 109),(R Z6839 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4940 u76 76),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u107 Z1828 107),Z5762,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),Z7159,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3437⟩,⟨⟨Z1001,Z5196,Z1001,Z1001⟩,⟨Z1983,(R Z5870 u124 124),Z1983,Z1983⟩,⟨(R u49 Z2700 49),(R Z7488 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4112 u76 76) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1327 26),Z5375,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2213 43),Z6676,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2890 u88 88),(R (R Z7767 u28 28) u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z344,Z4619,Z344,Z344⟩,⟨(R u93 (R u87 Z1609 87) 93),(R Z5494 u22 22),(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R u109 Z2357 109),(R Z6868 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4963 u22 22) u76 76) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1869,Z5782,Z1869,Z1869⟩,⟨(R u113 Z2558 113),Z7240,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3501⟩,⟨⟨(R Z1038 u88 88),(R (R Z5219 u22 22) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2021,Z6102,Z2021,Z2021⟩,⟨Z2763,(R Z7617 u64 64),Z2763,Z2763⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4252,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1394,(R Z5394 u124 124),Z1394,Z1394⟩,⟨(R u107 Z2236 107),Z6742,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u62 Z2957 62),Z7792,(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4672,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u80 Z1657 80),(R Z5669 u124 124),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6973 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3263⟩,⟨⟨Z883,(R Z5017 u76 76),Z883,Z883⟩,⟨Z1887,(R Z5808 u124 124),Z1887,Z1887⟩,⟨(R u113 Z2617 113),(R Z7401 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3575⟩,⟨⟨Z1127,Z5273,Z1127,Z1127⟩,⟨(R u8 Z2053 8),Z6332,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2809 u23 23),(R Z7656 u88 88),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1194 87),(R Z5300 u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2086,(R (R Z6456 u28 28) u88 88),Z2086,Z2086⟩,⟨Z2834,(R Z7691 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u1 Z195 1),(R Z4368 u22 22),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1497 93),(R (R Z5451 u22 22) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6808 u28 28),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u107 Z3037 107),(R Z7847 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4922 u22 22) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1778,Z5701,Z1778,Z1778⟩,⟨(R u113 Z2513 113),(R Z7036 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3380⟩,⟨⟨(R u87 Z979 87),(R Z5041 u76 76),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1964,(R Z5844 u124 124),Z1964,Z1964⟩,⟨Z2673,Z7455,Z2673,Z2673⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4064 u22 22) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1296,(R (R Z5324 u22 22) u124 124),Z1296,Z1296⟩,⟨Z2176,Z6582,Z2176,Z2176⟩,⟨Z2867,(R Z7750 u28 28),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z281 78),(R Z4580 u124 124),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1578,(R Z5480 u22 22),Z1578,Z1578⟩,⟨(R u109 Z2322 109),(R Z6843 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4946 u76 76),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1849,Z5767,Z1849,Z1849⟩,⟨(R u49 Z2529 49),(R Z7169 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3463⟩,⟨⟨Z1017,Z5203,Z1017,Z1017⟩,⟨Z1987,Z5978,Z1987,Z1987⟩,⟨(R u113 Z2714 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4196 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1371,(R Z5379 u124 124),Z1371,Z1371⟩,⟨(R u43 Z2223 43),(R Z6698 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2902 49),(R Z7775 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u8 Z354 8),Z4635,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 (R u87 Z1613 87) 93),(R Z5499 u22 22),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6872,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3237⟩,⟨⟨(R Z776 u77 77),(R Z4994 u76 76),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1875,Z5789,Z1875,Z1875⟩,⟨(R u49 Z2586 49),(R Z7253 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3521⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z5250,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2035,Z6162,Z2035,Z2035⟩,⟨Z2773,(R (R Z7643 u28 28) u88 88),Z2773,Z2773⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4330 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1400,Z5403,Z1400,Z1400⟩,⟨(R u107 Z2240 107),Z6758,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 (R u26 Z2964 26) 62),Z7805,(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4680,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u80 Z1670 80),Z5675,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u80 Z2479 80),(R Z6992 u28 28),(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z925,(R Z5022 u76 76),Z925,Z925⟩,⟨(R u45 Z1892 45),(R Z5815 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2645,(R Z7422 u64 64),Z2645,Z2645⟩,Z3614⟩,⟨⟨Z1139,Z5279,Z1139,Z1139⟩,⟨(R u8 Z2058 8),Z6366,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2815,(R (R Z7666 u64 64) u88 88),Z2815,Z2815⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5306,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R Z2097 u72 72),(R Z6476 u88 88),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2844,Z7703,Z2844,Z2844⟩⟩,⟨⟨(R u1 Z206 1),Z4492,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 (R Z1513 u77 77) 93),(R Z5466 u22 22),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u45 Z2306 45),(R Z6822 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3045 107),(R Z7852 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4929 u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1782,Z5753,Z1782,Z1782⟩,⟨(R u113 Z2517 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3394⟩,⟨⟨Z986,(R Z5046 u76 76),Z986,Z986⟩,⟨Z1970,(R Z5854 u124 124),Z1970,Z1970⟩,⟨(R Z2678 u124 124),(R Z7460 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4084 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1313 26),Z5355,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2196,Z6594,Z2196,Z2196⟩,⟨Z2872,(R Z7757 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u78 Z293 78),Z4604,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1594 u23 23) u29 29),(R Z5484 u22 22),(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨Z2329,(R (R Z6847 u28 28) u64 64),Z2329,Z2329⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4954 u22 22) u76 76),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1858,(R Z5771 u124 124),Z1858,Z1858⟩,⟨(R u113 Z2550 113),Z7193,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3488⟩,⟨⟨Z1024,(R Z5210 u22 22),Z1024,Z1024⟩,⟨Z1992,(R Z5992 u28 28),Z1992,Z1992⟩,⟨(R u113 Z2726 113),Z7535,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4228,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1385 u28 28),Z5385,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2227 107),(R Z6719 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2930 113),Z7782,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4640 u124 124),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1617,(R Z5505 u22 22),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6882 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3244⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4998 u76 76),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1879,Z5796,Z1879,Z1879⟩,⟨(R u113 Z2602 113),Z7261,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3546⟩,⟨⟨(R u93 (R u87 Z1070 87) 93),Z5254,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2044,Z6218,Z2044,Z2044⟩,⟨(R Z2782 u126 126),(R (R Z7648 u28 28) u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3795⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4340 u22 22),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1409,Z5408,Z1409,Z1409⟩,⟨(R u43 Z2244 43),(R Z6783 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7829 u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z459,Z4692,Z459,Z459⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5681,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2490 49),Z7003,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3315 u124 124)⟩,⟨⟨(R Z933 u90 90),(R (R Z5026 u76 76) u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u109 Z1924 109),Z5822,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2649,(R (R Z7433 u64 64) u88 88),Z2649,Z2649⟩,Z3618⟩,⟨⟨(R Z1144 u88 88),Z5284,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2063,(R Z6402 u88 88),Z2063,Z2063⟩,⟨Z2819,(R Z7673 u88 88),Z2819,Z2819⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u8 Z1220 8),(R Z5315 u22 22),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2101 u72 72),(R (R Z6490 u64 64) u88 88),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2852,(R Z7729 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z227 65),Z4556,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 (R Z1518 u77 77) 93),(R (R Z5470 u22 22) u124 124),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u45 Z2311 45),(R Z6829 u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R Z587 u16 16),(R Z4933 u76 76),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u107 Z1815 107),Z5757,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),Z7141,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3432⟩,⟨⟨Z993,(R (R Z5051 u76 76) u124 124),Z993,Z993⟩,⟨Z1976,(R Z5861 u124 124),Z1976,Z1976⟩,⟨(R u49 Z2682 49),(R Z7478 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4102 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z1317 26),(R Z5360 u124 124),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2203,(R Z6600 u64 64),Z2203,Z2203⟩,⟨Z2880,(R (R Z7762 u28 28) u64 64),Z2880,Z2880⟩⟩,⟨⟨(R Z326 u23 23),(R Z4611 u124 124),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u93 Z1602 93),(R Z5489 u22 22),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 Z2334 45),Z6854,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R u62 Z3184 62) u64 64)⟩,⟨⟨Z724,(R (R Z4959 u22 22) u76 76),Z724,Z724⟩,⟨Z1863,(R Z5776 u124 124),Z1863,Z1863⟩,⟨(R u113 Z2554 113),(R Z7226 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3495⟩,⟨⟨Z1031,(R Z5215 u22 22),Z1031,Z1031⟩,⟨Z1996,Z6012,Z1996,Z1996⟩,⟨(R u62 Z2745 62),(R Z7556 u64 64),(R u62 Z2745 62),(R u62 Z2745 62)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4240,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1390,Z5390,Z1390,Z1390⟩,⟨(R u107 Z2232 107),(R Z6730 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2946,Z7787,Z2946,Z2946⟩⟩,⟨⟨(R u8 Z369 8),Z4656,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5665,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6895,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3258⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5013 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1883,Z5801,Z1883,Z1883⟩,⟨(R u113 Z2612 113),(R Z7289 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3564⟩,⟨⟨(R u93 Z1077 93),Z5269,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2049,(R Z6304 u88 88),Z2049,Z2049⟩,⟨Z2787,(R Z7652 u88 88),Z2787,Z2787⟩,Z3811⟩⟩,⟨⟨⟨Z183,(R Z4352 u22 22),Z183,Z183⟩,⟨Z1444,Z5414,Z1444,Z1444⟩,⟨(R u43 Z2248 43),Z6791,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2999,(R Z7836 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z481 u14 14),Z4706,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1754,Z5686,Z1754,Z1754⟩,⟨(R u49 Z2505 49),(R Z7015 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3322⟩,⟨⟨(R Z958 u23 23),(R Z5031 u76 76),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1939,Z5827,Z1939,Z1939⟩,⟨Z2653,Z7442,Z2653,Z2653⟩,Z3633⟩,⟨⟨(R u87 Z1186 87),(R Z5289 u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u8 Z2068 8),Z6422,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u87 Z2823 87),(R Z7678 u88 88),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3866,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u87 Z1191 87),Z5297,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2080,Z6442,Z2080,Z2080⟩,⟨(R u87 Z2831 87),(R (R Z7686 u64 64) u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z4365 u22 22),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5448 u22 22),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u107 Z2269 107),Z6800,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3011 43),(R Z7842 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4726 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1771,Z5697,Z1771,Z1771⟩,⟨(R u113 Z2510 113),(R Z7030 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3372⟩,⟨⟨Z970,(R Z5037 u76 76),Z970,Z970⟩,⟨Z1956,(R Z5836 u124 124),Z1956,Z1956⟩,⟨Z2666,(R Z7451 u28 28),Z2666,Z2666⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4056 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1280 u29 29),(R Z5321 u22 22),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6562 u28 28),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2864 u64 64),(R (R Z7740 u28 28) u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z247,Z4572,Z247,Z247⟩,⟨(R u93 (R u78 Z1553 78) 93),(R Z5476 u22 22),(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u109 Z2316 109),(R Z6840 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨(R u45 Z631 45),(R Z4942 u76 76),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1833,Z5763,Z1833,Z1833⟩,⟨(R u49 Z2526 49),Z7161,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3439⟩,⟨⟨Z1002,Z5198,Z1002,Z1002⟩,⟨Z1984,Z5970,Z1984,Z1984⟩,⟨(R u113 Z2708 113),(R (R Z7502 u28 28) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4118 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u26 Z1330 26) u28 28),Z5376,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u43 Z2214 43),Z6682,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2891 u88 88),(R (R Z7768 u28 28) u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u87 Z345 87),Z4620,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u93 Z1610 93),(R Z5495 u22 22),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6869,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z755 80),(R (R Z4965 u22 22) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1870,(R Z5783 u124 124),Z1870,Z1870⟩,⟨(R u49 Z2576 49),Z7246,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3506⟩,⟨⟨(R Z1040 u88 88),(R Z5221 u22 22),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2022,Z6118,Z2022,Z2022⟩,⟨Z2764,(R Z7626 u64 64),Z2764,Z2764⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4274,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1395,Z5396,Z1395,Z1395⟩,⟨(R u107 Z2237 107),(R Z6747 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u62 Z2958 62),(R Z7793 u64 64),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z406,Z4676,Z406,Z406⟩,⟨(R u80 Z1661 80),Z5671,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6976 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3298⟩,⟨⟨(R Z906 u22 22),(R (R Z5018 u76 76) u124 124),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1888,Z5810,Z1888,Z1888⟩,⟨Z2626,Z7402,Z2626,Z2626⟩,Z3578⟩,⟨⟨Z1128,(R Z5274 u124 124),Z1128,Z1128⟩,⟨Z2054,(R Z6348 u64 64),Z2054,Z2054⟩,⟨(R Z2810 u23 23),(R Z7657 u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5302,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2087,(R Z6458 u88 88),Z2087,Z2087⟩,⟨Z2840,(R Z7693 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z199 1),Z4477,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u93 Z1501 93),(R Z5453 u22 22),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2299 45),Z6812,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3041 107),(R Z7848 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4925 u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1779,(R Z5702 u124 124),Z1779,Z1779⟩,⟨(R u113 Z2514 113),(R Z7052 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3388⟩,⟨⟨(R u87 Z980 87),(R Z5042 u76 76),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1965,Z5849,Z1965,Z1965⟩,⟨(R Z2675 u124 124),Z7457,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4073 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1299 93),(R Z5326 u22 22),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2177,Z6586,Z2177,Z2177⟩,⟨Z2868,(R Z7754 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z282 78),Z4586,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1579,(R Z5481 u22 22),Z1579,Z1579⟩,⟨(R u109 Z2323 109),(R Z6844 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4947 u76 76),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1850,Z5768,Z1850,Z1850⟩,⟨(R u49 Z2531 49),(R Z7172 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3464⟩,⟨⟨Z1018,Z5204,Z1018,Z1018⟩,⟨Z1988,(R Z5982 u88 88),Z1988,Z1988⟩,⟨(R u113 Z2718 113),(R Z7526 u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4214,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1377,Z5381,Z1377,Z1377⟩,⟨(R u43 Z2224 43),(R Z6700 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2921 113),Z7776,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4636,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 Z1614 93),(R (R Z5500 u22 22) u124 124),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6873 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3238⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4995 u76 76),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1876,Z5792,Z1876,Z1876⟩,⟨(R u49 Z2588 49),(R Z7255 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3524⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z5251,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2038,(R Z6166 u64 64),Z2038,Z2038⟩,⟨Z2776,(R (R Z7644 u28 28) u88 88),Z2776,Z2776⟩,Z3774⟩⟩,⟨⟨⟨Z139,(R Z4332 u22 22),Z139,Z139⟩,⟨Z1403,Z5404,Z1403,Z1403⟩,⟨(R u107 Z2241 107),Z6779,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z7817 u64 64),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4681 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1673 u88 88),Z5676,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u80 Z2480 80),(R Z6997 u28 28),(R u80 Z2480 80),(R u80 Z2480 80)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R Z930 u90 90),(R Z5023 u76 76),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u45 Z1899 45),Z5817,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2646,(R (R Z7424 u28 28) u88 88),Z2646,Z2646⟩,Z3615⟩,⟨⟨Z1140,Z5280,Z1140,Z1140⟩,⟨(R u8 Z2059 8),Z6384,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2816,(R Z7667 u88 88),Z2816,Z2816⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5307 u124 124),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R Z2098 u72 72),(R Z6478 u88 88),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2846,(R Z7704 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u1 Z211 1),Z4496,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u93 (R Z1515 u77 77) 93),(R Z5467 u22 22),(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u45 Z2308 45),(R Z6823 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z559 u76 76),(R Z4930 u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1784,Z5754,Z1784,Z1784⟩,⟨(R u113 Z2518 113),(R Z7131 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3395⟩,⟨⟨Z989,(R Z5047 u76 76),Z989,Z989⟩,⟨Z1972,Z5856,Z1972,Z1972⟩,⟨(R Z2679 u124 124),Z7462,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4092 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1314 26),Z5356,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2197,(R Z6597 u64 64),Z2197,Z2197⟩,⟨Z2874,(R (R Z7758 u28 28) u64 64),Z2874,Z2874⟩⟩,⟨⟨(R Z296 u72 72),Z4608,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1598 u23 23) u29 29),(R (R Z5485 u22 22) u124 124),(R (R Z1598 u23 23) u29 29),(R (R Z1598 u23 23) u29 29)⟩,⟨(R u45 Z2330 45),Z6850,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R u62 Z3180 62) u64 64)⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R Z4956 u22 22) u76 76),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1859,Z5773,Z1859,Z1859⟩,⟨(R u113 Z2551 113),Z7194,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3489⟩,⟨⟨Z1025,(R Z5212 u22 22),Z1025,Z1025⟩,⟨Z1993,Z6006,Z1993,Z1993⟩,⟨Z2731,Z7536,Z2731,Z2731⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4232,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1387,Z5386,Z1387,Z1387⟩,⟨(R u107 Z2228 107),(R Z6721 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2934 113),Z7783,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z363 8),Z4646,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u87 Z1618 87),(R (R Z5507 u22 22) u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6883 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3246⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4999 u76 76) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1880,Z5797,Z1880,Z1880⟩,⟨(R u113 Z2603 113),Z7263,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3547⟩,⟨⟨(R u87 Z1071 87),(R Z5255 u124 124),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2046,Z6296,Z2046,Z2046⟩,⟨(R Z2784 u126 126),(R (R Z7649 u28 28) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3799⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4346 u22 22),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1410,(R Z5409 u124 124),Z1410,Z1410⟩,⟨(R u43 Z2245 43),Z6784,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7832 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u26 Z462 26),Z4696,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5682,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2491 49),Z7005,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R Z934 u90 90),(R Z5028 u76 76),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z1925 109),Z5823,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2650,(R Z7434 u28 28),Z2650,Z2650⟩,Z3619⟩,⟨⟨(R Z1145 u88 88),Z5285,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u8 Z2064 8),Z6406,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2820 87),(R Z7674 u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u8 Z1221 8),(R Z5317 u22 22),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6492 u64 64) u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2853,(R Z7732 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z232 65),Z4560,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1519,(R Z5472 u22 22),Z1519,Z1519⟩,⟨(R u45 Z2312 45),Z6830,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4934 u76 76) u124 124),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u107 Z1818 107),(R Z5758 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,(R Z7144 u64 64),Z2522,Z2522⟩,Z3433⟩,⟨⟨Z995,(R Z5053 u76 76),Z995,Z995⟩,⟨Z1979,(R Z5863 u124 124),Z1979,Z1979⟩,⟨(R u49 Z2688 49),(R Z7482 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4103 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1324 26),Z5362,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2204,Z6606,Z2204,Z2204⟩,⟨Z2883,(R Z7763 u28 28),Z2883,Z2883⟩⟩,⟨⟨(R u87 Z340 87),(R Z4612 u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1603 87),(R Z5490 u22 22),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6855 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3211⟩,⟨⟨(R Z746 u16 16),(R (R Z4960 u22 22) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1864,Z5778,Z1864,Z1864⟩,⟨(R u113 Z2555 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3496⟩,⟨⟨Z1035,(R Z5216 u22 22),Z1035,Z1035⟩,⟨Z2017,Z6050,Z2017,Z2017⟩,⟨(R u62 Z2748 62),(R (R Z7577 u64 64) u88 88),(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4242 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1391,Z5391,Z1391,Z1391⟩,⟨(R u107 Z2233 107),(R Z6736 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 Z2947 62),Z7788,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u8 Z372 8),Z4657,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5666,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2435,(R Z6900 u64 64),Z2435,Z2435⟩,Z3260⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5014 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1884,Z5802,Z1884,Z1884⟩,⟨(R u113 Z2613 113),(R Z7291 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3566⟩,⟨⟨(R u93 (R u87 Z1082 87) 93),Z5270,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2050,(R Z6312 u28 28),Z2050,Z2050⟩,⟨Z2793,(R Z7653 u88 88),Z2793,Z2793⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4357 u22 22) u124 124),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5416 u124 124),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u43 Z2249 43),(R Z6792 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3002 43),Z7837,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u78 Z492 78),Z4708,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1755,Z5689,Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z7016,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3325⟩,⟨⟨(R Z959 u23 23),(R Z5032 u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1943,Z5828,Z1943,Z1943⟩,⟨Z2654,(R Z7443 u64 64),Z2654,Z2654⟩,Z3635⟩,⟨⟨(R u87 Z1187 87),Z5291,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u8 Z2069 8),Z6426,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2827,(R Z7679 u88 88),Z2827,Z2827⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32032 ok32032)
