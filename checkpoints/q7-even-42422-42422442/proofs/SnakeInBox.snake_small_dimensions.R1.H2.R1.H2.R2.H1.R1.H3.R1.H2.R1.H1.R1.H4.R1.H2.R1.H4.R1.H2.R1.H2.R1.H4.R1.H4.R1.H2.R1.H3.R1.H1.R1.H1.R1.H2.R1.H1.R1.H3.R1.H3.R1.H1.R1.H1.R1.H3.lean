import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s22297 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83565568294936) (lf 90117) (lf 90117)) (node (lf 26941055131685) (lf 139652204838996) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448841) (lf 129757942218856) (lf 5436448841) (lf 5436448841)) (lf 17047486656)) (node (node (lf 10403029131) (lf 123151745089564) (lf 10403029131) (lf 10403029131)) (node (lf 12148170917) (lf 9371900862525073948744) (lf 12148170917) (lf 12148170917)) (lf 2056347) (lf 3490135)) (node (node (lf 792713258540826760) (lf 98966650126366) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 140200551866551) (lf 114358739402766) (lf 140200551866551) (lf 140200551866551)) (lf 15638249672) (lf 112161125400604)) (node (node (lf 1302559) (lf 1144052852273938472) (lf 1302559) (lf 1302559)) (node (lf 128107668906181) (lf 134156257230956) (lf 128107668906181) (lf 128107668906181)) (lf 8389566517) (lf 1144037461594194016))) (node (node (node (lf 1597587) (lf 9371720692151699734552) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 7600977391653600460852) (lf 97318390243469) (lf 97318390243469)) (lf 123709085524113) (lf 3522841)) (node (node (lf 95117487743115) (lf 15033171996) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282388647) (lf 96766150443016) (lf 12282388647) (lf 12282388647)) (lf 876647) (lf 3408249)) (node (node (lf 46732801187861) (lf 7600896314765679738910) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581233) (lf 129752305074196) (lf 1581233) (lf 1581233)) (lf 8389500973) (lf 1135014320024813612)) (node (node (lf 1351843) (lf 9371783753541599313964) (lf 1351843) (lf 1351843)) (node (lf 15772278987) (lf 129753378816036) (lf 15772278987) (lf 15772278987)) (lf 2023543) (lf 1143993478645252112))) (node (node (node (lf 2617368583) (lf 9297996766251510611992) (lf 2617368583) (lf 2617368583)) (node (lf 4362477609) (lf 9298086854736732602422) (lf 4362477609) (lf 4362477609)) (lf 729159) (lf 3162411)) (node (node (lf 87420906365063) (lf 1144014369366392860) (lf 87420906365063) (lf 87420906365063)) (node (lf 12886392984) (lf 114358336749576) (lf 12886392984) (lf 12886392984)) (lf 7315693637) (lf 3539327)) (node (node (lf 3691241495) (lf 12080021544) (lf 3691241495) (lf 3691241495)) (node (lf 8412670172896167502018) (lf 134151559610406) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1957999) (lf 17047249022)) (node (node (lf 1368103) (lf 102266795671606) (lf 1368103) (lf 1368103)) (node (lf 936861435992506508) (lf 104465013653546) (lf 936861435992506508) (lf 936861435992506508)) (lf 16980599027) (lf 105562780467216))) (node (node (node (lf 40134926082057) (lf 810734797835190300) (lf 40134926082057) (lf 40134926082057)) (node (lf 133602945179827) (lf 9371954898024021098554) (lf 133602945179827) (lf 133602945179827)) (lf 5973385241) (lf 3440961)) (node (node (lf 44531361898505) (lf 1008918473160097820) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564735) (lf 93467883945996) (lf 1564735) (lf 1564735)) (lf 16577798375) (lf 1135014318682636312)) (node (node (lf 1261056275853262856) (lf 900825483422728232) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 44535120437257) (lf 1704016) (lf 44535120437257) (lf 44535120437257)) (lf 7315726385) (lf 927847087293972544)) (node (node (lf 57727649128485) (lf 123158187999296) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405532684431) (lf 8560226095687728234544) (lf 131405532684431) (lf 131405532684431)) (lf 210015244697710) (lf 9297996761853464100880)))) (node (node (node (node (lf 1138821) (lf 837753097467166744) (lf 1138821) (lf 1138821)) (node (lf 59926403964965) (lf 7822239241346715402292) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510223433) (lf 134156257230956) (lf 6510223433) (lf 6510223433)) (lf 3514795)) (node (node (lf 11476787339) (lf 837764092583575580) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573461) (lf 9371873843126332932172) (lf 134702322573461) (lf 134702322573461)) (lf 1024097) (lf 3490145)) (node (node (lf 936845489248256136) (lf 112160789856286) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1144019871287689398) (lf 90169885884436) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 16040960235) (lf 116561319460892)) (node (node (lf 1288063580368977934) (lf 109962706092076) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 119311039013001) (lf 7010510435711887654948) (lf 119311039013001) (lf 119311039013001)) (lf 139104664576213) (lf 83572547584016))) (node (node (node (lf 9463472261) (lf 105563317338136) (lf 9463472261) (lf 9463472261)) (node (lf 792728653582860428) (lf 9371864822732938641460) (lf 792728653582860428) (lf 792728653582860428)) (lf 1008921229322158224) (lf 3408159)) (node (node (lf 112709673787525) (lf 864790088797028380) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819292311) (lf 6125057697579801018376) (lf 12819292311) (lf 12819292311)) (lf 1876163) (lf 3506553)) (node (node (lf 117110136283283) (lf 7600923336363444011038) (lf 117110136283283) (lf 117110136283283)) (node (lf 1663171) (lf 96768029491236) (lf 1663171) (lf 1663171)) (lf 139104127639725) (lf 13087752250)) (node (node (lf 1351717) (lf 9371900847131911159852) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 8560226089090658467876) (lf 1679437) (lf 1679437)) (lf 17114783987) (lf 8264852992934283558928))) (node (node (node (lf 13355786375) (lf 9298059816646293913624) (lf 13355786375) (lf 13355786375)) (node (lf 105564995944592) (lf 9371954895824997842998) (lf 105564995944592) (lf 105564995944592)) (lf 581655) (lf 3227955)) (node (node (lf 113810124955783) (lf 954865381221548060) (lf 113810124955783) (lf 113810124955783)) (node (lf 172627486793778) (lf 8707908112678497615880) (lf 172627486793778) (lf 172627486793778)) (lf 16443580645) (lf 864780748316999696)) (node (node (lf 12282175639) (lf 13422362664) (lf 12282175639) (lf 12282175639)) (node (lf 8412670172895966150788) (lf 129753781469226) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1144045712696983758) (lf 954870335600754742)) (node (node (lf 100066766635142) (lf 123157516910646) (lf 100066766635142) (lf 100066766635142)) (node (lf 1695823) (lf 130853293113386) (lf 1695823) (lf 1695823)) (lf 17114816747) (lf 123154966773776))) (node (node (node (lf 84122371432581) (lf 918821190502694940) (lf 84122371432581) (lf 84122371432581)) (node (lf 133603213631667) (lf 8265060184905422045248) (lf 133603213631667) (lf 133603213631667)) (lf 729161) (lf 3547567)) (node (node (lf 44533509398541) (lf 1008919572671741980) (lf 44533509398541) (lf 44533509398541)) (node (lf 35738356211743) (lf 114358605185036) (lf 35738356211743) (lf 35738356211743)) (lf 16040911047) (lf 10939072540)) (node (node (lf 10268893321) (lf 1008916274136809512) (lf 10268893321) (lf 10268893321)) (node (lf 99135754527523827993837576) (lf 1998964) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1657385143260479536) (lf 1144019869408149568)) (node (node (lf 10920940892388331929608) (lf 123158724870216) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1071971074416623758) (lf 8781695110963702595632) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 17114816751) (lf 7600923328666862616592)))) (node (node (node (node (lf 1138823) (lf 1143997876691763224) (lf 1138823) (lf 1138823)) (node (lf 59926672416781) (lf 7822257255745224917044) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085573325) (lf 8781695118660283990078) (lf 123709085573325) (lf 123709085573325)) (lf 3457297)) (node (node (lf 7453250302387237781643) (lf 12080021532) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322458773) (lf 9372081008709192351820) (lf 134702322458773) (lf 134702322458773)) (lf 696349) (lf 3441009)) (node (node (lf 12013707411) (lf 139648580960286) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028272) (lf 130851816718356) (lf 175926223028272) (lf 175926223028272)) (lf 16846282987) (lf 139651063988252)) (node (node (lf 104464276209814) (lf 123156845821996) (lf 104464276209814) (lf 104464276209814)) (node (lf 7969930299079227113608) (lf 93469494558756) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139104664461493) (lf 79167521783824))) (node (node (node (lf 10000375941) (lf 138548666662936) (lf 10000375941) (lf 10000375941)) (node (lf 1062944631225090188) (lf 9371900851529957670964) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 134704738771141) (lf 3522847)) (node (node (lf 918813498284261508) (lf 954862082686615580) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653868811560468630) (lf 8560027915313891016712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892547) (lf 3391869)) (node (node (lf 810731505810817156) (lf 8265060166213724373022) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 117111747322053) (lf 114360215797796) (lf 117111747322053) (lf 117111747322053)) (lf 130307497500845) (lf 13691805772)) (node (node (lf 88255274414894044026257412) (lf 105565196386356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912724082829) (lf 96768163708966) (lf 114912724082829) (lf 114912724082829)) (lf 16577781943) (lf 1008885487810969616))) (node (node (node (lf 11208417415) (lf 9298086838244058185752) (lf 11208417415) (lf 11208417415)) (node (lf 12886352016) (lf 7600923351756606799930) (lf 12886352016) (lf 12886352016)) (lf 2023641) (lf 3424567)) (node (node (lf 927828394321764490) (lf 954868679756480540) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 102816351084699) (lf 81373255860236) (lf 102816351084699) (lf 102816351084699)) (lf 15906676933) (lf 1144003925214478352)) (node (node (lf 12282224791) (lf 900818886352863272) (lf 12282224791) (lf 12282224791)) (node (lf 15503794375) (lf 127555160834096) (lf 15503794375) (lf 15503794375)) (lf 139654017630414) (lf 900827140340645946)) (node (node (lf 1035927981061849222) (lf 112162668904506) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322920481182758518798) (lf 104465416306736) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 9372081034555501134010) (lf 9297969740255699828752))) (node (node (node (lf 684626317392527492) (lf 1144001175226662940) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8929061900174174208146) (lf 7600977402648716738632) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 14564368585) (lf 3424585)) (node (node (lf 114908697059469) (lf 10603528222) (lf 114908697059469) (lf 114908697059469)) (node (lf 69823216705591) (lf 8707800028486463782924) (lf 69823216705591) (lf 69823216705591)) (lf 9076870068535266164902) (lf 107214463729692)) (node (node (lf 972861642219094152) (lf 1135019264605519912) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 128106595147973) (lf 134153572876356) (lf 128106595147973) (lf 128106595147973)) (lf 16577896691) (lf 1135017070347386952)) (node (node (lf 102815948431499) (lf 116561923440716) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750412365) (lf 127556100358206) (lf 53331750412365) (lf 53331750412365)) (lf 1148555360443678910) (lf 8265060158517142978576)))) (node (node (node (node (lf 1204363) (lf 10200875032) (lf 1204363) (lf 1204363)) (node (lf 130304007577771) (lf 7600923348458071916596) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085573265) (lf 8781713156148537688168) (lf 123709085573265) (lf 123709085573265)) (lf 3408153)) (node (node (lf 42334217707533) (lf 13422362652) (lf 42334217707533) (lf 42334217707533)) (node (lf 11437512784544503578646) (lf 76974940848136) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1843297) (lf 3277173)) (node (node (lf 1220629) (lf 7379517371482252951582) (lf 1220629) (lf 1220629)) (node (lf 21475369008) (lf 96766955749396) (lf 21475369008) (lf 21475369008)) (lf 15772246187) (lf 1008913529518686238)) (node (node (lf 303139) (lf 7379535393577343860780) (lf 303139) (lf 303139)) (node (lf 8560262142083443753096) (lf 97867541135396) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1135041812513980596) (lf 837748699420655632))) (node (node (node (lf 13221666949) (lf 9297978751853001097240) (lf 13221666949) (lf 13221666949)) (node (lf 35737416605713) (lf 8264979114614571089974) (lf 35737416605713) (lf 35737416605713)) (lf 118761551593620) (lf 3211559)) (node (node (lf 1171471) (lf 918834384642424860) (lf 1171471) (lf 1171471)) (node (lf 12953493657) (lf 8560036922513145774088) (lf 12953493657) (lf 12953493657)) (lf 1925283) (lf 3408255)) (node (node (lf 954862087250813060) (lf 8265096195010743402526) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 117111478853765) (lf 1359910) (lf 117111478853765) (lf 117111478853765)) (lf 1067481769849749676) (lf 15033983072)) (node (node (lf 1026919682631049378) (lf 116560312827956) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912724033677) (lf 8560226090190170095654) (lf 114912724033677) (lf 114912724033677)) (lf 206716105818200) (lf 9371720687753653223440))) (node (node (node (lf 40134925950983) (lf 9371954879332323426328) (lf 40134925950983) (lf 40134925950983)) (node (lf 92484965266054652776169490) (lf 9298077849736501100602) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 2023575) (lf 3391803)) (node (node (lf 9346855575561) (lf 927851479636181020) (lf 9346855575561) (lf 9346855575561)) (node (lf 1126004372998078618) (lf 114358605185036) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15369543845) (lf 878304192119652376)) (node (node (lf 1261021641035644936) (lf 1008906378532012072) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 15503777927) (lf 1458226) (lf 15503777927) (lf 15503777927)) (lf 7449944145) (lf 1008913531397734458)) (node (node (lf 26940786663433) (lf 109964048269376) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405666967695) (lf 129754184122416) (lf 131405666967695) (lf 131405666967695)) (lf 16980599021) (lf 7379535378184181071888))) (node (node (node (lf 900803498022609030) (lf 102258474024988) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 64324987412501) (lf 8265069196502723313736) (lf 64324987412501) (lf 64324987412501)) (lf 14564270233) (lf 3440975)) (node (node (lf 97316510998665) (lf 1144001175226744862) (lf 97316510998665) (lf 97316510998665)) (node (lf 106115691405471) (lf 127552879132686) (lf 106115691405471) (lf 106115691405471)) (lf 7047028777) (lf 107214866432028)) (node (node (lf 12550627475) (lf 1144027563506122792) (lf 12550627475) (lf 12550627475)) (node (lf 128106595147913) (lf 129757942218856) (lf 128106595147913) (lf 128106595147913)) (lf 16846315699) (lf 1144026468625399884)) (node (node (lf 1053936882281627786) (lf 123159127523406) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6510223439) (lf 127556503011396) (lf 6510223439) (lf 6510223439)) (lf 16980385985) (lf 9298113855443775946768))))) (node (node (node (node (node (lf 155653) (lf 10200776728) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 138553498501216) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223437) (lf 130857453863016) (lf 6510223437) (lf 6510223437)) (lf 16913268928)) (node (node (lf 11476770955) (lf 138546786926620) (lf 11476770955) (lf 11476770955)) (node (lf 12148170901) (lf 9372081006510169096264) (lf 12148170901) (lf 12148170901)) (lf 16778870938) (lf 3375457)) (node (node (lf 936828446616682632) (lf 100066161770526) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 140200551866527) (lf 8781505941087655018510) (lf 140200551866527) (lf 140200551866527)) (lf 15638233288) (lf 112163272884252)) (node (node (lf 157232243326990) (lf 100067101294636) (lf 157232243326990) (lf 157232243326990)) (node (lf 119310502109321) (lf 134156391448686) (lf 119310502109321) (lf 119310502109321)) (lf 7852433461) (lf 1144037463741677664))) (node (node (node (lf 7158066364012550996100) (lf 98966247473176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 7822338320538517733428) (lf 130304007577765) (lf 130304007577765)) (lf 1008921229322191048) (lf 3375389)) (node (node (lf 112709673787531) (lf 16912449564) (lf 112709673787531) (lf 112709673787531)) (node (lf 12282388631) (lf 1114120) (lf 12282388631) (lf 12282388631)) (lf 1892581) (lf 3424633)) (node (node (lf 83418980840616371454885892) (lf 8264979101420431556638) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 565315) (lf 134150351650836) (lf 565315) (lf 565315)) (lf 7315497005) (lf 12080930868)) (node (node (lf 1368227) (lf 8265042159511796252716) (lf 1368227) (lf 1368227)) (node (lf 13893197963) (lf 130852890460196) (lf 13893197963) (lf 13893197963)) (lf 1040503) (lf 86871082516496))) (node (node (node (lf 9597689991) (lf 7527136356769936703512) (lf 9597689991) (lf 9597689991)) (node (lf 3288670225) (lf 8265096208204882935862) (lf 3288670225) (lf 3288670225)) (lf 974937) (lf 3244331)) (node (node (lf 113809185431687) (lf 900822184887795740) (lf 113809185431687) (lf 113809185431687)) (node (lf 12886376600) (lf 127552476479496) (lf 12886376600) (lf 12886376600)) (lf 7315693605) (lf 107212047613968)) (node (node (lf 10268893331) (lf 12214255656) (lf 10268893331) (lf 10268893331)) (node (lf 7822338331541218279556) (lf 96768432144426) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8523735119) (lf 1008905283517022260)) (node (node (lf 10847144904496058220550) (lf 105565330604086) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1062963875027697804) (lf 114360618450986) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16980599019) (lf 109960827043856))) (node (node (node (lf 84122371432583) (lf 819741997224149020) (lf 84122371432583) (lf 84122371432583)) (node (lf 102816485367955) (lf 7527172407557188288576) (lf 102816485367955) (lf 102816485367955)) (lf 6510288969) (lf 3473729)) (node (node (lf 44533509398543) (lf 1135019264605519900) (lf 44533509398543) (lf 44533509398543)) (node (lf 35738356244535) (lf 96766418878476) (lf 35738356244535) (lf 35738356244535)) (lf 15638257863) (lf 1144021517937393688)) (node (node (lf 1261056275853246472) (lf 918839882200645672) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 57729259970569) (lf 1900648) (lf 57729259970569) (lf 57729259970569)) (lf 7315529777) (lf 954870336271843392)) (node (node (lf 57727112224777) (lf 138551351017536) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071971074416656582) (lf 8707800048277673082928) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 210015244697662) (lf 9371783738148436525072)))) (node (node (node (node (lf 1204357) (lf 918817891967795224) (lf 1204357) (lf 1204357)) (node (lf 59926403964941) (lf 8264961099116549947444) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436416017) (lf 8560226103384309628990) (lf 5436416017) (lf 5436416017)) (lf 3547567)) (node (node (lf 13624270987) (lf 900814488306286620) (lf 13624270987) (lf 13624270987)) (node (lf 12148056213) (lf 8265096220299510841420) (lf 12148056213) (lf 12148056213)) (lf 794653) (lf 3514795)) (node (node (lf 936845489248239752) (lf 116558836432926) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1144019871287689374) (lf 1212436) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 16846266603) (lf 123158389325852)) (node (node (lf 1288063580368977934) (lf 112161729380396) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 128107132035209) (lf 7674593222366639472676) (lf 128107132035209) (lf 128107132035209)) (lf 139104664576181) (lf 7526956208386795044880))) (node (node (node (lf 10000343173) (lf 109961363914776) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693907620) (lf 7822347327737772490804) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1008921229187940496) (lf 3440927)) (node (node (lf 112711552868493) (lf 900818886352863260) (lf 112711552868493) (lf 112711552868493)) (node (lf 16577454263) (lf 6493992579054663139336) (lf 16577454263) (lf 16577454263)) (lf 1876131) (lf 3539321)) (node (node (lf 117108257235077) (lf 8265006123018195828766) (lf 117108257235077) (lf 117108257235077)) (node (lf 1613893) (lf 1343524) (lf 1613893) (lf 1613893)) (lf 130307900154029) (lf 12886237248)) (node (node (lf 29140078370853) (lf 9371954890327439704108) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928551661581) (lf 8707908128071660404772) (lf 59928551661581) (lf 59928551661581)) (lf 16577880247) (lf 9297870661063897497616))) (node (node (node (lf 10134610055) (lf 8265060162915189489688) (lf 10134610055) (lf 10134610055)) (node (lf 12886352044) (lf 9372080996614564446262) (lf 12886352044) (lf 12886352044)) (lf 974871) (lf 3391797)) (node (node (lf 711647915559436422) (lf 1008908577555300380) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015911276715) (lf 8781695088973470040072) (lf 105015911276715) (lf 105015911276715)) (lf 15638241477) (lf 878307490117713936)) (node (node (lf 10671546515) (lf 15033172008) (lf 10671546515) (lf 10671546515)) (node (lf 1630279) (lf 1441840) (lf 1630279) (lf 1630279)) (lf 139654017663206) (lf 1008906383028650038)) (node (node (lf 126456052375714) (lf 138550679928886) (lf 126456052375714) (lf 126456052375714)) (node (lf 1504262754050629702) (lf 134151828045866) (lf 1504262754050629702) (lf 1504262754050629702)) (lf 17114816699) (lf 138548129792016))) (node (node (node (lf 110510650499205) (lf 927828389891653660) (lf 110510650499205) (lf 110510650499205)) (node (lf 133602945163411) (lf 8265069192104676802624) (lf 133602945163411) (lf 133602945163411)) (lf 5973286937) (lf 3227973)) (node (node (lf 44533509398537) (lf 1135030259721961500) (lf 44533509398537) (lf 44533509398537)) (node (lf 69823350956087) (lf 127552744914956) (lf 69823350956087) (lf 69823350956087)) (lf 16040911015) (lf 13086556188)) (node (node (lf 10268876937) (lf 1135017065582231592) (lf 10268876937) (lf 10268876937)) (node (lf 99135754527527676485877768) (lf 130854635290686) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1657385142991847472) (lf 1144021520621748288)) (node (node (lf 10920940892388331913224) (lf 138551887888456) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1071970524325265550) (lf 8781713125362212110384) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 17114816703) (lf 8265006115321614434320)))) (node (node (node (node (lf 1204359) (lf 86871619387416) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 8264979113515059462196) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858316945) (lf 8707908152260916215888) (lf 114912858316945) (lf 114912858316945)) (lf 3277077)) (node (node (lf 1155085) (lf 12214255644) (lf 1155085) (lf 1155085)) (node (lf 1098977826827436180) (lf 9298113889528636407886) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1024077) (lf 3457393)) (node (node (lf 12013723795) (lf 7822230222052832739358) (lf 12013723795) (lf 12013723795)) (node (lf 21475369022) (lf 134150351650836) (lf 21475369022) (lf 21475369022)) (lf 16040943819) (lf 10940039198)) (node (node (lf 104464276209806) (lf 138550008840236) (lf 104464276209806) (lf 104464276209806)) (node (lf 8560226109437932765320) (lf 96768029491236) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104664330421) (lf 9663905808))) (node (node (node (lf 11074117765) (lf 139648178307096) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693858444) (lf 9298167918430513791028) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 134704738771093) (lf 3178789)) (node (node (lf 918828891648401546) (lf 1144013269854748700) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12953510069) (lf 8781388844198808289288) (lf 12953510069) (lf 12953510069)) (lf 1892515) (lf 3416479)) (node (node (lf 954846693886673028) (lf 9298077834343338311710) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125907840344261) (lf 127554355527716) (lf 125907840344261) (lf 125907840344261)) (lf 139104127393965) (lf 13826023502)) (node (node (lf 99517413499013) (lf 109963242962996) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886871749) (lf 7674638259462424887334) (lf 130305886871749) (lf 130305886871749)) (lf 1144050111280365750) (lf 1134986279256391696))) (node (node (node (lf 13356032135) (lf 8265096191712208519192) (lf 13356032135) (lf 13356032135)) (node (lf 105564995944592) (lf 8265006138411358617658) (lf 105564995944592) (lf 105564995944592)) (lf 1777815) (lf 3506487)) (node (node (lf 927828394321764486) (lf 1008911876090232860) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 138001260109995) (lf 93467883945996) (lf 138001260109995) (lf 138001260109995)) (lf 15906676901) (lf 1144021517400522768)) (node (node (lf 12282159239) (lf 918833285130780712) (lf 12282159239) (lf 12282159239)) (node (lf 13490512007) (lf 129754184122416) (lf 13490512007) (lf 13490512007)) (lf 7449976937) (lf 918841538850160698)) (node (node (lf 26940786663461) (lf 116560715481146) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858300559) (lf 107763951239216) (lf 114912858300559) (lf 114912858300559)) (lf 2072701) (lf 8264961079325340647440))) (node (node (node (lf 7379382255801213173892) (lf 327708) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1482805) (lf 8265060189303468556360) (lf 1482805) (lf 1482805)) (lf 14564368537) (lf 3457353)) (node (node (lf 97316511015049) (lf 819741997224230942) (lf 97316511015049) (lf 97316511015049)) (node (lf 69823216705567) (lf 8707908114877520871436) (lf 69823216705567) (lf 69823216705567)) (lf 1908841) (lf 100066497314844)) (node (node (lf 10671579283) (lf 1144026463994478632) (lf 10671579283) (lf 10671579283)) (node (lf 110514274869385) (lf 127557308317776) (lf 110514274869385) (lf 110514274869385)) (lf 16846332147) (lf 1144024269602144328)) (node (node (lf 129205167038635) (lf 123158993305676) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465229) (lf 129755123646526) (lf 5436465229) (lf 5436465229)) (lf 17114833121) (lf 9298077826646756917264)))) (node (node (node (node (lf 1335435) (lf 1008889885857480728) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 9371810779537410097204) (lf 95119232770189) (lf 95119232770189)) (lf 123709085556937) (lf 3424537)) (node (node (lf 42334217805837) (lf 13690830876) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512780695877238806) (lf 78074452492296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 193520556769360) (lf 3309941)) (node (node (lf 29139004497941) (lf 8264961087021922041886) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953575601) (lf 97866467393556) (lf 12953575601) (lf 12953575601)) (lf 9224444023324234301610) (lf 1335336)) (node (node (lf 319523) (lf 7527109346167288709164) (lf 319523) (lf 319523)) (node (lf 13893214411) (lf 104464611000356) (lf 13893214411) (lf 13893214411)) (lf 1135041812513849524) (lf 918813493921284112))) (node (node (node (lf 13221798021) (lf 9371765728147973521432) (lf 13221798021) (lf 13221798021)) (node (lf 4362477613) (lf 9298059833138968330294) (lf 4362477613) (lf 4362477613)) (lf 134154915848340) (lf 3227943)) (node (node (lf 43432789811215) (lf 954863182198259740) (lf 43432789811215) (lf 43432789811215)) (node (lf 12886393012) (lf 8781397851398063046664) (lf 12886393012) (lf 12886393012)) (lf 1990851) (lf 3441023)) (node (node (lf 1237015) (lf 9298113863140357341214) (lf 1237015) (lf 1237015)) (node (lf 125908377247941) (lf 104464745218086) (lf 125908377247941) (lf 125908377247941)) (lf 1135037413930401964) (lf 16912769148)) (node (node (lf 1026915284114751620) (lf 123157382692916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323533) (lf 8707908129171172032550) (lf 130306155323533) (lf 130306155323533)) (lf 206716105719896) (lf 98965710602256))) (node (node (node (lf 22541666230281) (lf 9372080980121890029592) (lf 22541666230281) (lf 22541666230281)) (node (lf 92487031319405306755432466) (lf 9298086856935755857978) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 135254427353238) (lf 3506491)) (node (node (lf 26939175854093) (lf 1144024264971190300) (lf 26939175854093) (lf 26939175854093)) (node (lf 1126004372998013082) (lf 129751768203276) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7047274535) (lf 900827138058944536)) (node (node (lf 10330573011789929414664) (lf 1144014369366392872) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8486430125394151096454) (lf 127555295051826) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449944113) (lf 1135014320964337722)) (node (node (lf 57727649128487) (lf 112163071557696) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405532717255) (lf 130853695766576) (lf 131405532717255) (lf 131405532717255)) (lf 16980549869) (lf 7527109330774125920272))) (node (node (node (lf 900803498022609028) (lf 109955994943516) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 64324987297813) (lf 9298086864632337252424) (lf 64324987297813) (lf 64324987297813)) (lf 1008925627771322520) (lf 3457359)) (node (node (lf 114908697043081) (lf 94568603549726) (lf 114908697043081) (lf 114908697043081)) (node (lf 140200686117051) (lf 130851414065166) (lf 140200686117051) (lf 140200686117051)) (lf 7047028777) (lf 105564055535644)) (node (node (lf 12550627467) (lf 1008922871206674472) (lf 12550627467) (lf 12550627467)) (node (lf 119311039013061) (lf 130857453863016) (lf 119311039013061) (lf 119311039013061)) (lf 1126035163149394098) (lf 1008922877850550356)) (node (node (lf 8633913990596238000266) (lf 139651802185806) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412305) (lf 127557308317776) (lf 53331750412305) (lf 53331750412305)) (lf 17047716064) (lf 9371954874934276915216))))) (node (node (node (node (node (lf 155659) (lf 810731499300290584) (lf 155659) (lf 155659)) (node (lf 59926672416811) (lf 139653010145376) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750395921) (lf 134155988795496) (lf 53331750395921) (lf 53331750395921)) (lf 3252619)) (node (node (lf 13624254603) (lf 139646432772124) (lf 13624254603) (lf 13624254603)) (node (lf 16443154611) (lf 8265069198701746569292) (lf 16443154611) (lf 16443154611)) (lf 794709) (lf 3440993)) (node (node (lf 7674638247921714299016) (lf 102265185058846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 140200551833759) (lf 8560226076996030562318) (lf 140200551833759) (lf 140200551833759)) (lf 7315742763) (lf 113260637044764)) (node (node (lf 157234323775510) (lf 102266124582956) (lf 157234323775510) (lf 157234323775510)) (node (lf 128106595131529) (lf 6494001601647080685604) (lf 128106595131529) (lf 128106595131529)) (lf 68727329169461) (lf 1144052856904466556))) (node (node (node (lf 2483101701) (lf 100065759117336) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 8265060178308352278580) (lf 130304007577741) (lf 130304007577741)) (lf 941365585509941392) (lf 3391773)) (node (node (lf 112711552835723) (lf 17046683676) (lf 112711552835723) (lf 112711552835723)) (node (lf 16577388723) (lf 104462731952136) (lf 16577388723) (lf 16577388723)) (lf 1925349) (lf 3449251)) (node (node (lf 99516071190675) (lf 7379562407478526738462) (lf 99516071190675) (lf 99516071190675)) (node (lf 1614019) (lf 9003074038853966594068) (lf 1614019) (lf 1614019)) (lf 68726792233005) (lf 13087719478)) (node (node (lf 1400995) (lf 8265060173910305767468) (lf 1400995) (lf 1400995)) (node (lf 15772246155) (lf 134151425392676) (lf 15772246155) (lf 15772246155)) (lf 974903) (lf 6715326490739862650896))) (node (node (node (lf 10134560903) (lf 7822320290746845429784) (lf 10134560903) (lf 10134560903)) (node (lf 4362477585) (lf 9298113876334496874550) (lf 4362477585) (lf 4362477585)) (lf 729111) (lf 3162419)) (node (node (lf 113810124972175) (lf 918836583665713180) (lf 113810124972175) (lf 113810124972175)) (node (lf 1531963) (lf 8560145008904202862600) (lf 1531963) (lf 1531963)) (lf 7852564549) (lf 13087408144)) (node (node (lf 10671562903) (lf 12482723880) (lf 10671562903) (lf 10671562903)) (node (lf 8412634141899923931268) (lf 1392682) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 140203773485263) (lf 1008913530995081268)) (node (node (lf 10847144912192639614982) (lf 112162400469046) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1062962225558880396) (lf 127554758180906) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16980598971) (lf 112159850332176))) (node (node (node (lf 110510650499207) (lf 837756396002066460) (lf 110510650499207) (lf 110510650499207)) (node (lf 133603213615283) (lf 7600959383852160712768) (lf 133603213615283) (lf 133603213615283)) (lf 794713) (lf 3506497)) (node (node (lf 26939175837705) (lf 1144026463994478620) (lf 26939175837705) (lf 26939175837705)) (node (lf 35738356244511) (lf 7674638245168773726220) (lf 35738356244511) (lf 35738356244511)) (lf 15638257831) (lf 89620801110044)) (node (node (lf 84122774184073) (lf 1144019866924613672) (lf 84122774184073) (lf 84122774184073)) (node (lf 99135754527527676485877828) (lf 1933420) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7047094321) (lf 1008911880586788928)) (node (node (lf 57727649128457) (lf 139650862661696) (lf 57727649128457) (lf 57727649128457)) (node (lf 936862535504150670) (lf 8781587024572645507120) (lf 936862535504150670) (lf 936862535504150670)) (lf 210015244632126) (lf 7379562399781945344016)))) (node (node (node (node (lf 1335429) (lf 1008889885857382424) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 9297978767246163886132) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223377) (lf 8707800055974254477374) (lf 6510223377) (lf 6510223377)) (lf 3244301)) (node (node (lf 11476885643) (lf 927836086473162780) (lf 11476885643) (lf 11476885643)) (node (lf 16443154597) (lf 9298113888429124780108) (lf 16443154597) (lf 16443154597)) (lf 696397) (lf 3285391)) (node (node (lf 3422724115) (lf 123155906297886) (lf 3422724115) (lf 3422724115)) (node (lf 1144019871287656606) (lf 107762072190996) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 15906726091) (lf 138551552344092)) (node (node (lf 105014032031887) (lf 113261241024556) (lf 105014032031887) (lf 105014032031887)) (node (lf 128107668906121) (lf 8560036937906308562980) (lf 128107668906121) (lf 128107668906121)) (lf 134706483601589) (lf 9297843639466133225488))) (node (node (node (lf 11074084997) (lf 112160387203096) (lf 11074084997) (lf 11074084997)) (node (lf 8707655931444491223180) (lf 9298086853637220974644) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1744981) (lf 3473695)) (node (node (lf 112711552835717) (lf 918833285130780700) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282290327) (lf 90169080578056) (lf 12282290327) (lf 12282290327)) (lf 1925351) (lf 3187075)) (node (node (lf 117110136316053) (lf 8265042151815214858270) (lf 117110136316053) (lf 117110136316053)) (node (lf 46734412161093) (lf 104464611000356) (lf 46734412161093) (lf 46734412161093)) (lf 139104127590605) (lf 13087801408)) (node (node (lf 88253503491431971867082756) (lf 100067638165556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912724082885) (lf 8781695104366632828964) (lf 114912724082885) (lf 114912724082885)) (lf 17114783975) (lf 9664004112))) (node (node (node (lf 11208351879) (lf 9298077831044803428376) (lf 11208351879) (lf 11208351879)) (node (lf 11879678096) (lf 7379562422871689527354) (lf 11879678096) (lf 11879678096)) (lf 1540295949652901910) (lf 3522869)) (node (node (lf 7600770206283894702214) (lf 1144016568389681180) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015911211163) (lf 78074720927756) (lf 105015911211163) (lf 105015911211163)) (lf 15638241445) (lf 900827137522073616)) (node (node (lf 12282159251) (lf 16912449576) (lf 12282159251) (lf 12282159251)) (node (lf 5302198343) (lf 104465416306736) (lf 5302198343) (lf 5302198343)) (lf 131407344877774) (lf 1008913531129298998)) (node (node (lf 126455045701766) (lf 105565599039546) (lf 126455045701766) (lf 126455045701766)) (node (lf 1504246261309030414) (lf 8560226092389193351210) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 16846315707) (lf 139647641436176))) (node (node (node (lf 110511187370117) (lf 954849988058529820) (lf 110511187370117) (lf 110511187370117)) (node (lf 8929061901273753084066) (lf 9298167925027583557696) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 729113) (lf 3260741)) (node (node (lf 10035389090457605750796) (lf 1144037459110920220) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 69823350956063) (lf 129751768203276) (lf 69823350956063) (lf 69823350956063)) (lf 16577781927) (lf 1335324)) (node (node (lf 14563877013) (lf 1144024264971190312) (lf 14563877013) (lf 14563877013)) (node (lf 99135754527527676485861384) (lf 114362363281476) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1657384043480219696) (lf 954873085252239432)) (node (node (lf 10994736873683535806474) (lf 139651399532616) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1712209) (lf 134152364916786) (lf 1712209) (lf 1712209)) (lf 17114783983) (lf 9298059812248247402512)))) (node (node (node (node (lf 1335431) (lf 7822131139562495524888) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 9297996781644673400884) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573321) (lf 8781695128555888640080) (lf 123709085573321) (lf 123709085573321)) (lf 3293461)) (node (node (lf 24740957921293) (lf 12482723868) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 9298167936022699835476) (lf 1499191) (lf 1499191)) (lf 630813) (lf 3482023)) (node (node (lf 12013756563) (lf 8264952079822667284510) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028272) (lf 90169885884436) (lf 175926223028272) (lf 175926223028272)) (lf 16040943787) (lf 13087522846)) (node (node (lf 104464276177038) (lf 139649520484396) (lf 104464276177038) (lf 104464276177038)) (node (lf 8560262138234951729288) (lf 7674638258362913259556) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 134705544077493) (lf 810727101253779472))) (node (node (node (lf 13221601413) (lf 9297969744653746339864) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 9371954894725486215220) (lf 1450033) (lf 1450033)) (lf 134704470204565) (lf 3227941)) (node (node (lf 918828891447050372) (lf 837769590141796380) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282405017) (lf 6494001586253917896712) (lf 12282405017) (lf 12282405017)) (lf 1990891) (lf 3359103)) (node (node (lf 954862087250813074) (lf 8265069173412979130398) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 112713432342661) (lf 134151425392676) (lf 112713432342661) (lf 112713432342661)) (lf 1135037413930598604) (lf 14228676692)) (node (node (lf 125906229502117) (lf 112162266251316) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886871693) (lf 8560081975002093977638) (lf 130305886871693) (lf 130305886871693)) (lf 1693418338862825560) (lf 94567664025616))) (node (node (node (lf 7305658333200028598407) (lf 9298113859841822457880) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 9298059835337991585850) (lf 1466419) (lf 1466419)) (lf 2023623) (lf 3522871)) (node (node (lf 927828394254614662) (lf 1144019866924613660) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 855786745484361882) (lf 96766418878476) (lf 855786745484361882) (lf 855786745484361882)) (lf 16443547845) (lf 107212584484888)) (node (node (lf 6715326495144419672198) (lf 927840484519739432) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 15503843527) (lf 130853695766576) (lf 15503843527) (lf 15503843527)) (lf 7449976913) (lf 954870335869190202)) (node (node (lf 22542605918217) (lf 123157785346106) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967751) (lf 114361021104176) (lf 131405666967751) (lf 131405666967751)) (lf 208915598835820) (lf 9297978747454954586128))) (node (node (node (lf 900799099506311300) (lf 98959536488476) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 29140480991253) (lf 9298077857433082495048) (lf 29140480991253) (lf 29140480991253)) (lf 15101272265) (lf 3490121)) (node (node (lf 114908697059465) (lf 900806791724859422) (lf 114908697059465) (lf 114908697059465)) (node (lf 69823216672799) (lf 96766553096206) (lf 69823216672799) (lf 69823216672799)) (lf 860233) (lf 107214597963804)) (node (node (lf 10671579275) (lf 1008919572671741992) (lf 10671579275) (lf 10671579275)) (node (lf 128107132035271) (lf 129756331606096) (lf 128107132035271) (lf 128107132035271)) (lf 16443662515) (lf 954875284275494988)) (node (node (lf 837764100167843978) (lf 138552156323916) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465225) (lf 130854635290686) (lf 5436465225) (lf 5436465225)) (lf 17114833089) (lf 9371864802941729341456)))) (node (node (node (node (lf 1597579) (lf 94568200896536) (lf 1597579) (lf 1597579)) (node (lf 130303739125925) (lf 7527172400960118521908) (lf 130303739125925) (lf 130303739125925)) (lf 114912724066449) (lf 3473689)) (node (node (lf 81000834017453136398098442) (lf 13825064988) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11437512784544503480342) (lf 78074452492296) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15101272273) (lf 3252619)) (node (node (lf 46731190542357) (lf 7379535385880762466334) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581247) (lf 104463537258516) (lf 1581247) (lf 1581247)) (lf 1941613) (lf 105564055535656)) (node (node (lf 352291) (lf 7822257251347178405932) (lf 352291) (lf 352291)) (node (lf 15772262603) (lf 114360215797796) (lf 15772262603) (lf 15772262603)) (lf 1103514964915290292) (lf 927820693310242832))) (node (node (node (lf 7231862348606289805445) (lf 7822257240352062128152) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288702993) (lf 8265060179407863906358) (lf 3288702993) (lf 3288702993)) (lf 1098997070629994644) (lf 3457321)) (node (node (lf 87420906365067) (lf 1008906378532012060) (lf 87420906365067) (lf 87420906365067)) (node (lf 105565331554456) (lf 96766150443016) (lf 105565331554456) (lf 105565331554456)) (lf 1990819) (lf 3473791)) (node (node (lf 2080579607) (lf 9371954882630858309662) (lf 2080579607) (lf 2080579607)) (node (lf 117111747289221) (lf 114360350015526) (lf 117111747289221) (lf 117111747289221)) (lf 9298226494919463764140) (lf 16913031292)) (node (node (lf 1026919682161262724) (lf 138550545711156) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886822541) (lf 8781695105466144456742) (lf 130305886822541) (lf 130305886822541)) (lf 206715971502168) (lf 100065222246416))) (node (node (node (lf 40133852274697) (lf 86864103194652) (lf 40133852274697) (lf 40133852274697)) (node (lf 102816619602099) (lf 8265096210403906191418) (lf 102816619602099) (lf 102816619602099)) (lf 1777753) (lf 3375425)) (node (node (lf 44531361898509) (lf 927853678659469340) (lf 44531361898509) (lf 44531361898509)) (node (lf 1126002723126591642) (lf 130851279847436) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7449927719) (lf 918841536568459288)) (node (node (lf 1261056275853262868) (lf 900822184887795752) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1646665) (lf 1556542) (lf 1646665) (lf 1646665)) (lf 7449747505) (lf 1144021520219095098)) (node (node (lf 57727112241161) (lf 113262583201856) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813078204559) (lf 134152230699056) (lf 113813078204559) (lf 113813078204559)) (lf 139105000128748) (lf 7600896307069098344464))) (node (node (node (lf 2885804043) (lf 112155286634524) (lf 2885804043) (lf 2885804043)) (node (lf 1387172460461703188) (lf 9371873840927309676616) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 2056395) (lf 3490127)) (node (node (lf 114910844559501) (lf 6862963501421172195358) (lf 114910844559501) (lf 114910844559501)) (node (lf 106115691372703) (lf 96766553096206) (lf 106115691372703) (lf 106115691372703)) (lf 128108541542600) (lf 107215269134364)) (node (node (lf 837756402512576650) (lf 1135030259721961512) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 128107132035269) (lf 134155988795496) (lf 128107132035269) (lf 128107132035269)) (lf 2007157) (lf 1135023667417153620)) (node (node (lf 1053944578863022218) (lf 123159530176596) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5436465169) (lf 129756331606096) (lf 5436465169) (lf 5436465169)) (lf 17047716032) (lf 9372080975723843518480))))) (node (node (node (node (node (lf 1106053) (lf 819738698689249304) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 139654889193596) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448785) (lf 130857722298476) (lf 5436448785) (lf 5436448785)) (lf 3318163)) (node (node (lf 10403045515) (lf 11543085084) (lf 10403045515) (lf 10403045515)) (node (lf 134702322573477) (lf 9298086866831360507980) (lf 134702322573477) (lf 134702322573477)) (lf 794701) (lf 3473761)) (node (node (lf 936845489248256140) (lf 109961766567966) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 864796144299327646) (lf 8781587005880947834894) (lf 864796144299327646) (lf 864796144299327646)) (lf 7449960491) (lf 116559171977244)) (node (node (lf 157234323775502) (lf 105564659515436) (lf 157234323775502) (lf 157234323775502)) (node (lf 128107668971721) (lf 91270471270436) (lf 128107668971721) (lf 128107668971721)) (lf 112434676543674628493180980) (lf 684626310076760080))) (node (node (node (lf 4630683653) (lf 102264782405656) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 9298077846437966217268) (lf 130303739076749) (lf 130303739076749)) (lf 1008921229322190992) (lf 3359007)) (node (node (lf 95117487743109) (lf 819754091852234780) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819292327) (lf 127552476479496) (lf 12819292327) (lf 12819292327)) (lf 1990885) (lf 3473785)) (node (node (lf 117108257235091) (lf 7527136360068471586846) (lf 117108257235091) (lf 117108257235091)) (node (lf 1630403) (lf 93469494558756) (lf 1630403) (lf 1630403)) (lf 139104127639757) (lf 12483584058)) (node (node (lf 1466531) (lf 9371864818334892130348) (lf 1466531) (lf 1466531)) (node (lf 8634004080183119200394) (lf 8560145024297365651492) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8523800631) (lf 6862900443329807499280))) (node (node (node (lf 11208302727) (lf 8265042148516679974936) (lf 11208302727) (lf 11208302727)) (node (lf 106114751766673) (lf 9298167919530025418806) (lf 106114751766673) (lf 106114751766673)) (lf 974919) (lf 3195187)) (node (node (lf 113810124955787) (lf 927843783054671900) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638576115755) (lf 8560226073697495678984) (lf 34638576115755) (lf 34638576115755)) (lf 15906709733) (lf 878304191582781456)) (node (node (lf 10268893319) (lf 12885426216) (lf 10268893319) (lf 10268893319)) (node (lf 8412670170696942895236) (lf 127554758180906) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 140203773452495) (lf 900827140072210486)) (node (node (lf 127005875298439) (lf 116560447045686) (lf 127005875298439) (lf 127005875298439)) (node (lf 1062963875027648652) (lf 129753781469226) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 17114816755) (lf 116557896908816))) (node (node (node (lf 110511187370119) (lf 900806791724777500) (lf 110511187370119) (lf 110511187370119)) (node (lf 102816619585683) (lf 7600977398250670227520) (lf 102816619585683) (lf 102816619585683)) (lf 6510288921) (lf 3522881)) (node (node (lf 44531361882121) (lf 954876376337989660) (lf 44531361882121) (lf 44531361882121)) (node (lf 69823350956091) (lf 104463000387596) (lf 69823350956091) (lf 69823350956091)) (lf 16577847527) (lf 107212987154460)) (node (node (lf 10268893333) (lf 918844280247222312) (lf 10268893333) (lf 10268893333)) (node (lf 99135164195684672269221896) (lf 1949806) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1657385143260479568) (lf 1135014321366990912)) (node (node (lf 10920940892388331929636) (lf 112163608428616) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1071971074416656526) (lf 8707908134668730171440) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1720444884563640382) (lf 7527136352371890192400)))) (node (node (node (node (lf 1597573) (lf 1134990677302804504) (lf 1597573) (lf 1597573)) (node (lf 59926672416805) (lf 9371765743541136310324) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912858317001) (lf 8781587032269226901566) (lf 114912858317001) (lf 114912858317001)) (lf 3375377)) (node (node (lf 13624500363) (lf 1008900880973791260) (lf 13624500363) (lf 13624500363)) (node (lf 16443154581) (lf 9298167931624653324364) (lf 16443154581) (lf 16443154581)) (lf 1024085) (lf 3375473)) (node (node (lf 10403094675) (lf 138549069316126) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 127553281785876) (lf 1581121) (lf 1581121)) (lf 15906726059) (lf 139648916504604)) (node (node (lf 87421510402190) (lf 116559775957036) (lf 87421510402190) (lf 87421510402190)) (node (lf 8560262142083443769540) (lf 8781397866791225835556) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104664461525) (lf 9371630615761105649680))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907596) (lf 8265096207105371308084) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 64327135043605) (lf 3490079)) (node (node (lf 774698310208405636) (lf 927840484519739420) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16577388711) (lf 7010501413119470108680) (lf 16577388711) (lf 16577388711)) (lf 1990887) (lf 3219847)) (node (node (lf 117110136283269) (lf 9298059819944828796958) (lf 117110136283269) (lf 117110136283269)) (node (lf 97926681115941660810297348) (lf 107763145932836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104127590573) (lf 13423370312)) (node (node (lf 88255274378863047984037892) (lf 102266661453876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323595) (lf 93469628776486) (lf 130306155323595) (lf 130306155323595)) (lf 17114783927) (lf 864770297587630096))) (node (node (node (lf 13355835527) (lf 9371864807339775852568) (lf 13355835527) (lf 13355835527)) (node (lf 105564995944592) (lf 7527136375461634375738) (lf 105564995944592) (lf 105564995944592)) (lf 1777863) (lf 3359031)) (node (node (lf 927820697673220230) (lf 927847081589604380) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 138001528610987) (lf 78074720927756) (lf 138001528610987) (lf 138001528610987)) (lf 16443613413) (lf 1135014318145765392)) (node (node (lf 10671546503) (lf 17046683688) (lf 10671546503) (lf 10671546503)) (node (lf 13893181639) (lf 114361021104176) (lf 13893181639) (lf 13893181639)) (lf 139654017663182) (lf 1135014320695902262)) (node (node (lf 1035927981061849222) (lf 109963645616186) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1504262754050629646) (lf 97868346441776) (lf 1504262754050629646) (lf 1504262754050629646)) (lf 16846250171) (lf 8264952072126085890064))) (node (node (node (lf 110511187435657) (lf 1008893184392282140) (lf 110511187435657) (lf 110511187435657)) (node (lf 8929043885775664726162) (lf 9371954901322555981888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 15101272277) (lf 3375433)) (node (node (lf 10035389090457605750792) (lf 1144052852273938460) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34638576148511) (lf 130851279847436) (lf 34638576148511) (lf 34638576148511)) (lf 15503777959) (lf 1597468)) (node (node (lf 14563877001) (lf 1008918473160097832) (lf 14563877001) (lf 14563877001)) (node (lf 114912455614661) (lf 127556503011396) (lf 114912455614661) (lf 114912455614661)) (lf 7852679219) (lf 1008916280780783688)) (node (node (lf 90068884532266470469812234) (lf 113263388508236) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523156041) (lf 107764890763326) (lf 44535523156041) (lf 44535523156041)) (lf 17114718399) (lf 9371846788543219826704)))) (node (node (node (node (lf 1597575) (lf 8264852997332330070040) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 7379562419573154644020) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858284177) (lf 8781713142954398154832) (lf 114912858284177) (lf 114912858284177)) (lf 3375385)) (node (node (lf 42333143965709) (lf 12885426204) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638307680295) (lf 76974940848136) (lf 34638307680295) (lf 34638307680295)) (lf 1024029) (lf 3506545)) (node (node (lf 801725406134829203) (lf 9297969747952281223198) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 175926223028272) (lf 93468420816916) (lf 175926223028272) (lf 175926223028272)) (lf 16846250155) (lf 1008895937332641822)) (node (node (lf 855771350710796430) (lf 7527082324569524437036) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8560262142083443769480) (lf 8560081973902582349860) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1135041812513980628) (lf 819734300642738192))) (node (node (node (lf 11074183301) (lf 8264961083723387158552) (lf 11074183301) (lf 11074183301)) (node (lf 3288703017) (lf 9372080995515052818484) (lf 3288703017) (lf 3288703017)) (lf 134154915848388) (lf 3162407)) (node (node (lf 918828891648401540) (lf 900819985864507420) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12953510041) (lf 7010510420318724866056) (lf 12953510041) (lf 12953510041)) (lf 1925315) (lf 3383707)) (node (node (lf 954862087049461892) (lf 9298086841542593069086) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 125908377215173) (lf 96768163708966) (lf 125908377215173) (lf 125908377215173)) (lf 1135037413930598572) (lf 15033720928)) (node (node (lf 810742502000967812) (lf 113261777895476) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130306155323589) (lf 8560145025396877279270) (lf 130306155323589) (lf 130306155323589)) (lf 206716105818216) (lf 6862963493724590800912))) (node (node (node (lf 1122313) (lf 9298167903037351002136) (lf 1122313) (lf 1122313)) (node (lf 32439284441139) (lf 8265060181606887161914) (lf 32439284441139) (lf 32439284441139)) (lf 1630359) (lf 3359035)) (node (node (lf 1187857) (lf 918844280247222300) (lf 1187857) (lf 1187857)) (node (lf 1126004372998078634) (lf 1146892) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16443547813) (lf 13087473688)) (node (node (lf 1253401) (lf 1008905279020367912) (lf 1253401) (lf 1253401)) (node (lf 13893165191) (lf 134152230699056) (lf 13893165191) (lf 13893165191)) (lf 7449976881) (lf 1008908582051905594)) (node (node (lf 57727112241189) (lf 138550948364346) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858267791) (lf 127555160834096) (lf 114912858267791) (lf 114912858267791)) (lf 16980599029) (lf 7084387473004291375120))) (node (node (node (lf 900803497552822404) (lf 100059182333980) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64324987412517) (lf 9371864833728054919240) (lf 64324987412517) (lf 64324987412517)) (lf 15101272217) (lf 3359055)) (node (node (lf 114910844559503) (lf 1008893184392364062) (lf 114910844559503) (lf 114910844559503)) (node (lf 106115691405495) (lf 1163278) (lf 106115691405495) (lf 106115691405495)) (lf 860201) (lf 102265520603164)) (node (node (lf 12550660251) (lf 1135020364117164072) (lf 12550660251) (lf 12550660251)) (node (lf 114912455614601) (lf 130855843250256) (lf 114912455614601) (lf 114912455614601)) (lf 16577880243) (lf 1135019269370642508)) (node (node (lf 1053944578930204834) (lf 139651667968076) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535523123217) (lf 134153170223166) (lf 44535523123217) (lf 44535523123217)) (lf 17114603713) (lf 9298086833846011674640)))) (node (node (node (node (lf 1335443) (lf 6862963498122637312024) (lf 1335443) (lf 1335443)) (node (lf 130303739125901) (lf 9298059832039456702516) (lf 130303739125901) (lf 130303739125901)) (lf 123709085556881) (lf 3490073)) (node (node (lf 81000834017453136398098436) (lf 14227767324) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12819292339) (lf 90169080578056) (lf 12819292339) (lf 12819292339)) (lf 15101264080) (lf 3375481)) (node (node (lf 46732801155093) (lf 7527109338470707314718) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953575601) (lf 127553281785876) (lf 12953575601) (lf 12953575601)) (lf 8389501005) (lf 918841537910636588)) (node (node (lf 417827) (lf 8264979109117012951084) (lf 417827) (lf 417827)) (node (lf 13758980235) (lf 127554355527716) (lf 13758980235) (lf 13758980235)) (lf 1135041811574325428) (lf 1008885487810871312))) (node (node (node (lf 2617319431) (lf 8264979098121896673304) (lf 2617319431) (lf 2617319431)) (node (lf 35737416572945) (lf 9298077847537477845046) (lf 35737416572945) (lf 35737416572945)) (lf 134154714382484) (lf 3522857)) (node (node (lf 113809185431691) (lf 1135007169977434140) (lf 113809185431691) (lf 113809185431691)) (node (lf 12215287960) (lf 8560081958509419560968) (lf 12215287960) (lf 12215287960)) (lf 8929278100447367282850) (lf 3506559)) (node (node (lf 3691192343) (lf 11543085096) (lf 3691192343) (lf 3691192343)) (node (lf 125908377182341) (lf 127554489745446) (lf 125908377182341) (lf 125908377182341)) (lf 1135037413527748780) (lf 17046986878)) (node (node (lf 8412526040113556504708) (lf 139650057355316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062963875027697860) (lf 96768432144426) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 17114833147) (lf 102264245534736))) (node (node (node (lf 40134926016521) (lf 10603446300) (lf 40134926016521) (lf 40134926016521)) (node (lf 100617462112403) (lf 9298113878533520130106) (lf 100617462112403) (lf 100617462112403)) (lf 729173) (lf 3408193)) (node (node (lf 26939175854089) (lf 954875276826345500) (lf 26939175854089) (lf 26939175854089)) (node (lf 9224227823600260169882) (lf 90169349013516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040927463) (lf 954870333587488792)) (node (node (lf 10330573011789929414664) (lf 1008908577555300392) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 57729796874309) (lf 1605700) (lf 57729796874309) (lf 57729796874309)) (lf 7315726417) (lf 918839888039215168)) (node (node (lf 26940786647049) (lf 116561118134336) (lf 26940786647049) (lf 26940786647049)) (node (lf 131405532717199) (lf 8560145030894435418160) (lf 131405532717199) (lf 131405532717199)) (lf 2089087) (lf 8264979093723850162192))) (node (node (node (lf 9597722763) (lf 113254932480028) (lf 9597722763) (lf 9597722763)) (node (lf 1387172460461588500) (lf 9298113886230101524552) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1663131) (lf 3424599)) (node (node (lf 114910844559497) (lf 9371720695450234617886) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015911309471) (lf 8560081961807954444302) (lf 105015911309471) (lf 105015911309471)) (lf 15638249700) (lf 109964249595932)) (node (node (lf 156132597465100) (lf 1144037459110920232) (lf 156132597465100) (lf 156132597465100)) (node (lf 114912455598217) (lf 130857722298476) (lf 114912455598217) (lf 114912455598217)) (lf 8389566549) (lf 1144030866671910996)) (node (node (lf 1417261) (lf 138552693194836) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 130855843250256) (lf 53331750395977) (lf 53331750395977)) (lf 139654889996480) (lf 711652306021744664))))))
set_option maxRecDepth 524288 in
private def p22297 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x358608d8d5f9a820c6269dc2ed048232f42228d3a8f73106c05987b915a9189e18b865d0cc21adc35286270d46061422585ba9abb189432f4d5b869a0daa6acc56d1aaf1a8c35286909a73176c1e34cdb85da168c09e846d1a72336a6aac5931a1531a616a817b034a31a26a9c13d02b9354612083189a9f016c0b047b98f72025c4d34d4d85ea30926a5c17102920aea6a4c47900de042c084807f016a00d401883911a8f115c0b84d4598ae1872077cd3701de23ea6a1c5bb0a8634fe69f86a69577013c0674ab395962acc0eb8aba8cef1adc33b40ef81de31c2674c5c519d134ee27b8c6098e333541604b29805202ba077c98702ee171449f8477028a335465d849f031e0b841f680b90496090463887b5062e0aec241866301160f4c34a80cf0c22005402180ef1a7605c40ea828b165131c666a82bb028a05dc2e280f5017a05c414782830bba0b740b1c1a518e105660b1844502b135060ae8cd70cc134fe2b586938d2a1a4a69ec337086d19162c9864488c3118468c4d3b831e2cdc02681c89a731adc32e869f0c2e0c5c2dd81e502c134de24589909997168c69b4cbf85ca04f41898cbf199534de1798c3a9a6311b46984129825e04a4011419782ee065a69ac39b090534ce09380229a630574697ccab0b7130ee61d81849a5b14045b14d2b8b460b9c6694cbd8c5e061218accbd062934a603480630045349e2c185b89a4b147c63346598d661962327c6b70c9d348e66e869e9a4316a42d684be9a3f11cc21d46678cd2199a68ec6bd0cf71a5433d4d1b80ba058268cc11d02b91afe17a86be9a2f025c56d4d158b4a30ba689c2e30625344612b82c89a1f13d428f8c009a1b0c0c6184d0b825a10ea684c4691a0f13d42dd4d05810a008a681c4cd0371339e17e8ce700860652673c2fd19ce32e40b980228d7f1afc6124d0188b233fe17c8c308c6319a43184cfd883e127a328c6a50ca133ee3428cd78d4a186a35fc6bf19ad3306660818499b7189c0c24cd185d6334466d4cbd997a1ad267cc65d062133de2e485c7097d33d60188131003202d2671c5c70af518be3178ce3062933ce2e583030be133c619884368d131a2c3444cef8c4a1862620cc4102b933b609e8cca80f70d4c22d407980f2001c03d4ceb84ba0b52674c25d05b1339e17e8151032133960ba80bd031d1956334865499c71a2c3324ce18286051c0114cdf8d06337635b86b499b7169c17585e299b305dc61882d9029605441374cd78b4e0bd42f14cd585fe05446184cd38bc6334635a86b7199f197418946298282095c17782c90cb21acc3148184999b0d3c1cb46b18d661ac2665c2e503093126624818499931a2c31746258d661892663c6890d161aa2662c2e9198730a4660c313197f189c65ec6b70cb932ee0a28c30997305d40c84cb7866210e265ac46d02c132ce27784ed08b532c628a854a839f068c27781ce9937068c15d82af08b613bc64d4caf896a12e408a8270995b12e42568047039932ae3548ca98d16187a653c083015d188631086328007066412c8003036132962878083043e07ea05bc08d090502ce0598009016d328e28781f6993f069c64f4ca189aa166264fc111051231b264ec07d03d9326e02981cc993302240fc4c97834e0a142ba826e992b02d41da84829927044401881309923138425f431b86360942647c21703f50cbe1a9802286470c8c217832e991b044409b4c8b88e2116a644c4c709fd321e26484fe839f014c0e7467d807219f2642c5090a6d320e0bd81790045320625a854a98ff05e416c4c7d89a614da356c51709051916238843a87670ecc24146218d5a1912305c60b0c411a6e23e83c28c0f161c09186070d350d26192834898f7014c22d46998d1a1a6263cc04d039918de356863698ef068401d84d9037918ee26f84fe8c0b181431d4c75864e013c1f084e906b5143629a850b8a1614342414c73803207c41384c718a1e07e2637c325007613641a246af8bde180230ac325007613641a346078c0e1852320c6ad0c81191e28785388c7318e435786468cd71a743354c6d8aea09c2635c1a1007613640dd46358d3a18d2634c51503f114fe237849e8a7714ec252853e8083067402081c281a71adc31340d181a2004406942878aea0a1c2ce4c67880213d46094b1f973e09ec58f44db807e136c0e14c65811e120a631c0890a1e07f2630c5a318bf16ec62ec31718b71a8c352866091eb13d427b88f498b31a9c62bc6950ce5140e23a8421093d140628184a30a013156237845a9563076c0e98ab08703020c10b80ae86e30e041b8845a98a714542a64c518a261522627c5cf0b9a12fa626cc39032e0e660ba802287270e6422783928cfb0c9421a84d50691144e289851109051826304867c9897137c2a54c498896178a623c34f082a0f92622c5c50bb9154628a81fc8a9f1544256854e98870584620c6270d6e185a61fc5af061530f60c38c3b8bc61afe317868b0d7d0b5e28c848285ab0b5c24082d49873052c0b98196986f132427e45278a4e14b425f4c35848a101c04b80ec986714a429784be986305dc0c84c2f84ae0a62616c25704f930ae23685b898530ba46124c278ab215546004c2582820612611c40d1843119c24d4085810202142414c1f8972129401b81be983b044413741af833206ba60dc0310161) (ReplayFast.packedGroup 6 0xdc727c4d7037d214e2328852988304f462081849c9b00e41a44e4b9a4616ea0adc05d02b5214e22f846d10a50dd61c3837508b5392627184e108b538f671e8b689c8f04fc0ae4e458b061f426bccd790bc5390e2d185a514913906236867f19ae16ec225815c9c7f00240fc4e3d96b209dc5954e3b843e058a71cc031046538de0f984be8cab1954360464d8c9a1aaa42ac5830b02215271acc2b1c67348c6b34a9b8b4a35e46b34139959a2a6c0728af4826b04e400581349c6300cc0574e2f8112008a63ec50f18f938b604181f89c570ca42414e298b0216e2713c34d01760f42712c05d09ea3692711c519011e07e2710c6531992353270fc17719d138762698e1b806606fa70cc5a30b71385e12e8e158b960b62709c05b1c2337bc3548ca902c1383e05d83ce9c1b02ec0c14e0b8a8e151425f4e0989a20d12703c175018e063a702c35b08b50f2e33c83ca9c0719fc2dd4e018086033a340c6810d5137766ee81829bff132461b8dfd895e16626fdc39f078937e631886aa9bef15cc2cc4df580fe02ba6f9c67f0b7137c62e585f09bdf13dc2de4d8f8cfe19c46c74ded88fe0f0a6f5c34d079537a606180229bcf371c2ee4de587a2037c2b54de384d215ea6f0c4d90691377e5b98b3d03ae2cc26eec4490799376e1f883ca984b0bbc6124dd98a8217c26ebc13f08c1375618281909ba711f42ee4dd18cf61af42f34dcf81761a326e6c0350689372e2bc8c1c9b5f0f2c68e85e082b704f405d815b19ae36ba6e4c34d017636bc6d6c67106d50d9e6d683669b8f11f41e24dc58b5e0c142f84dbd8b4636f26e1c013026101ee025807a9b8335bc2414dbf889616e26dec5430bc136ee01880ae84c316ac130857a9b73034c6a645cf85b20b542e78c989b6f168c2f04db585a6120a6d2cda5195635526d9c019026136c6257859684bf053412f4daf8c56060a6d6c44902c11ad62be86b487bf144c1ef83a69b570d3c1f24da98b7e18026d3c39f0781369609f81609b4700bc1a14da1899e14da6cfc39d09051a8e0a986a29a7333c41988d388c13182434b4d9d8296008a6cdc5a30bc5097e12f81169b3313541a2459f87360f8a2cdc59f094e166a6cbc14b022d3656289854c9b23132c1a24d8f9b2216d26c6c67f1b1a363c195857d087d364e01d84d9037d331e663849a9b23111c1b24d8f89ea16f26c6c6710cfe13d46c5c365088e16ea673c6770795328e21b843b025e0d1264ec437191f00e41a24c738a860f2a61ec4cb06812ac6021804907c91ade015802f08711ace0a986a58092116a351c14d00451a560a88ce68d1b0bcc61e468b834a328a334c1a5191d136e0cd8c9c84b707645584259803631ca0f7c1dd09b5067e0cf825a83db067c12c41c38336070a0e2c19b038906760ce81ec836306740f74199833206c20d6c199035918fe334863e8c9b19a432646818d161a0233ac68b0ce9184634a86108c7b1a5431e444d8d4a113233fc6a50d45192e359864a8caf1adc32b46138d1a184a226c67f08991a06340844c9b130a142ba8113054609ba678c47119e1361e0a28190985716946154d6d88f235b264cc1a5193131e60d18c7898c70694631428789ae0a1a636c1a718d936162758c528aa306942a841bf834206fa0dec1a103790d061928340868f0c941a341b9834206e20ddc1a1037506de0d081b683a3068c0e841f5834a07d20e6c1a30399072e0d181ca8393068c0e443a786520e9a1a1c3250685338e0408c1a868b0c941a2435b864e0d6a0fec1a503f907de0d281f683f706940fd41f9834a07e2138c1a704e109be0d3826e84db069c1364c1d834e3072339c4750ce516a62d48ce2994b06946524d83828605c26c0c02f00e135fe1a8845a9afb0d3c20b83969af70e6c1e14d799a4616e26bbc02900e135d626485971ae712bc27f4d3d8b1e34f20acc4fb02b135ae1a7845a8ce7106c24f461f848615aa0acc06108da0564225844702c2187430f86950d1619cc35483690b7a3466195857d086d340e34a84470ce60daa4d4c0bd0182008a4d0c1451a19267e2d285b8933b04f4665415988da13ec47e85bb08921a9c35486950d1619cc30f836902b20cac08c843891fb11b403084fb103f05843dcccab0b75189e20883be830b04f40c2461b8342340a077c0ef091617cc4c8425389ee189a077c98701de24fc129861b09161ee44ce8d6a8f73267c23a881e8c3726146958821048213dc23683190cc21a94351861b0b7616f4225857d1a3205744d486b5823210ea129c98701de24fc245825308ee11e435a4253930e23f4245893f134234ac4d582410a06094c3dc4d7185ca330422286268f731ee424f49a1927e14044ccc4f716c523f6245898701de24fc4d0899f048223f42818253169523f649f84f704822664280846918c20b8417688fd028a127c5a8819501ee094a6b7c5c30b8212fa4d1c4810bb919c63528670933b11bc69584911351207e245845d1342207c4cc899f0b46018427d846f0b762674354811d0d16187c0ac46b58d6a268a6b6c14500de05c26b5cd2b13551ad64cf89ab09f611a42d182e70d3b16ec34f86b70d6a178a324c69d0c9135a666385ba9acf0bc42d385e29acb0bc46884d558b4a16ea69dc4731aa934de054802281df03bc4c38d37127e17cc69d89949ac710dc67883370a71)) (q (ReplayFast.packedGroup 6 0x7b623681ec9e770b947404f3983f612940df4f37864e116a79ac5bf01093cce05080a70045360e23981271b053cc664484c71df93cbe1318bf78286045a5f7c14700a92c7658e8bef085e2fda6a3c44f1a8d349e1a98054978701bc78c8bc299cf0e5c1c884cb06911c1e22f8d268deb1c1c38480228de71bd43798022956b13d455a468f8a86350c2b5844119ce1a3a6a1c5a31a8516de2db84430b793cb62d18def8a86179c68e83ce9a7f160c22f824109ee34fc6f74f2b828e019c0b84dab882e36aa6d7c5431b5d3ca623a8415093d3c9e227849e9deb106424f844f08a60f9423f818e8387068c0e14eb183463bd23dbceb10f6d3c962368d4e9b4b11b46d24f138a1e3c4a539c3f914e53c8e264863a8297052c0c74e578402395a70bc3011c2d3c862368d549e2313547884f1f89be3222762c0831d893c7601681b6908b11b44224e1f811207d26eac1511ba90bfe17f8e1e8aef15dc25a84af0a9a15e42f84e51828a33fa69ec46f087133261488e508d7311c469e465b85ce366a2d4c2650b5117962a185e48cb30b2432d865919921ae46244e818c5e061a1f4c3e907ce0d5c74043df8906022c1ef4f1b80920dcc1ad4ab982ee063a3bbc3eb08451c861928327096212a42388ab88e3f1c7c39085230eed3c6625884a909fd1c7e28f85210e3d189e19283290c4d30562378436971b0ca425b8327096210645c64c13864a0ca420f83be971f0c9419384b1095211d42108ab989fe0e3a559cab9156607740f18b8e977b0c9425d84a908e610e421b812d0b312eb66098be10aae30525c6c54b07c52b2e2a583ea957f150c3a04ab995962ef40ea8bac84b72aa455f825b171a077c55c4bc3864a0c9c23c8394973b2e745e14c4985e63122166c2cd09053c5e1938f158b5e3c525dac5c509052e5e037847907212afe5548abf172e07545da4f158292116a789c2190a7119a604186689e2310d41a3451189be144425f4e3388da38cc6aa429b88da169409f8d550d3e193c14d4f0f800e3c3600480d48e771cec39e84be9c7707e416e41ef810638ea0cdc19b03dd092607c82489d6b00cc75a4f0b894a06ea784c4cd1e0f00cc0dd4f0589ca072a781c4e5054e072a780c4cd1dff00b40dd430d84ba0c3277ec4ad0a71207e2728c888c43139402381d083db04f440f419983da18840cc4efb89d6072a77cc54311393bde02681c89deb13940e14ef3808e0732778c04703913bbe478894f0d7e250a776c35d0845070e0e68017097d00fe01f81c29dd712940fe4ee989d60732773c30f0c01141e06b80d0833b141c0ce4ee581ae02c20e1c4dd038514ae29584be9dc702242a84ee188ca126a76fc4eb18f106be01281ae9dbb143c10c8c989db711dc67e4ed98aea09ba538c40314e129ce1f983f514e529c61fc840914e13b5e28485349dab043c04380229da7054417e81949ba311a427a8d8e98e7150c63985a71ba13b462398069025605c25eccae31726084c5ec4ecf83ee07f404182329d9b00bc265838506893b2e28784d3043a14e2764c4f709ea25a2763cb7f16aa15845bd4ec5843600cc05a4ec389ea1bfa760c48709162394691c5a31a452e161ae84fc956b13dc43d4aab89ea2542554caab03c2076c0f28aa895572aac0f181d715692aae5c28aaa9d7f135c146859c9d7b2f145cf820117ad3aee5cf8aeb041a2f5a757caa7167e07545994bc7805601da5cecb9d040e2ba2570cbc71d5e2b841048ade9d5f082c7574bc795da2e841038bc69337001c00981329113075c0ed8b928f6f1edc444809713351dbe27a876e9d7305f42414eb7802a005c6904eb589a606ea759c4d703713ac6758809b012a1f6a758c79901322312757c21317213ab60428dba970b07745c24eab810a39fc0574ea9886e04da753c4d303713a9627085b28b9f05dc2e74ea3823232da063c0c9018e008a750c32116953a7e2be8cf09d3b020c0584e9b806e00ec21c4e99896212dc2a64e978956003425e81310b3210ea74ac4df09fa3a4e252854c9a0f169417a8c3a8d6b19fc66b86b4998f11942048cc71a0d351623684f500ba05846a2836c9d2311b40ae4e2588da389235ac46d0d6a30aa747c67f1a111a061a686808d6b1ad40ae4e8988de3a1c2ba8c1d1d11173e2e781929d1b133c2cc4e85886e3a1421d4e8b8ab62d9a744c59909aa10e2743c43b086e0444742c0390261348e2dc8d230bc13a0e2df84829d030e8c0114cb788e232da572c407012e2b9273fc031006a10e24d4cd971351372e16d8dcb05a926a64d483999b2e06540c9814f073139f623e83be9cf705dc0c94e7988a6115c1ca4e7786ae030c1f24e75896a1672739cb59161609d45954d9782e6052c0c8465382e6365a0c5c2ef028234543298cc9031539c617c81929cdf052c67f4e6d8a660f12731c029016137ce6f9862a984b398c6124e6b82f209ba734c11b1615399e2bc826e9b3b053c6ce4c7388020d346394d659aca196435c8d66908b117c2348844918316942d188c08d031a042dd4d1582823452732c3a70905398e66486529a2b0bbc68a4e6181aa10640654e5f8452318c1194e5d8b4a168c5254e5b8b0215fc5174e559caa397472d8bbe9cbb08041068ae09cb7081c5714e55972639545c84e598402083c5e34e5784122f6272ac20315bd394e257859c9ca3) (q (ReplayFast.packedGroup 6 0x15f42c18a3f1982198454685af0292112c33f853f182a3154684836f14e9182652c8cbf1099062613e8ffb08ee18643398edb093e0fb420887b30b3618240c484f512ba22dc33082450cfe29142c185b68c130c042d78df10a8230dc27a90010b061fe45498245069a02ec3044c3794fe34fc4b547b38f6606241b2866112bb13d445b8245062e0ba44e548b788d21f543fb85a50d0305043404189987a1fb453d818914751ece18085af029237c422d854118ea1ecc45b84f506ca404a45bc5010fda29ec4b580bb09ee2be230ccffb04fa401c30c84770a7e0fb445b8421082a1fcc5438245017625747f88a3e92bb0c042d781491be2116c4b88541069613dc304c56b0c120f4245bc3ed14ea13d41b28691116e402451f48b787da0c042d78df10a8215ac12089708c9b04f46a24619951a1244471427da00e16047ee827d13a219cc5b48dfd186e25745b145d589ea2d8a13ec58104fa3fe21e5c41f1ee109f624b8dbf05d20b842c090070796175413e86730f36091443e831918b63f9a13ec53f07da11bc13e88b71fae1e5a13ec46f0a7e16bc0a490111be23154274835b0d66014c0b882b10232095455a827d0c9a16da2eac3cb08de125c6df82e10b02401c2ea86191e5219cc416846d1aa6046469e843b09aa37f47b785990ae21ac62a68df08c3314fc79088028bab186466b860b0d62198435585d5063215842db4f21827a36fc1748581202a22dc7908796a02b04f41f68dbf05c216bc6f88541113610443c982451a8a0c6446c865d1c1f19dc70750138d2215aa1e5c3cb1b7f160418986610cfe330446bc4451b7d0f2e29f84210832107c1f68497200e0b8417488b908de16bc6f8854111ae23741b2834d07953f5e1b282451fad40462d781491be20f5422d500f89ea34b2650c439194210ea806c51f16c9401e2499006a01731d422d500998520d943155007892a228a802c30f0bf90d9627a84690cfe0d942238d08a0070c3c30150018a022df27ffc4f516f93ff6448811d10453fee18782c29ff3166c5b44df3985216946f9419b8b4a0ba40cd4ff78b0626f27fac2e50625317e1708316948b29fc522846909ea169462f418985d2050405d81889fe709043474ff185d205040c4495d89ea3f7427b895c9fc7051c7c64e5b9fc6120a54aca951cb628ca6bfc5b11afd3fbe11f894a8e0f16bc1808df08c9f193c3834fed869e105c6734a9584e6396c2c18a949fd716442c584be98bf0ba462f4d71848a13d46b847078d3e1c1a7eec2e51fba11146604fdd85ca0c4c6608fdd0cc13fa62918ada9f4731bc7d183449fcf13dc2db4fe598ba16e27f1c5cb1e920b6c7f0c519074d3f7e12283189fbb19fc6df461d865a18727edc4f516f10a8e151845a9fb316042bf89b89faf198418c4fd588de10ea7e9c475069e10541c8432f864e0cba7d1c4d1045534662378e7f1f29340e34f8d088b7b1a8c6cd8d6a86cb19fc33885bd1a320d9261ec2450fd92db623685a305da3e8a30ecb6d187a2dca0f6c1ed1a0618727e8c0b9188d35166a28f21065615f460a4f2188da017427a8161195616da65ac4190a7d30ae26384fc8c73090427b8d70853b19840cdc67f19ae19447908c2b1d2232d414c829d0ade04340cd419f8482252a0cdc19f0c72066a7e7c2ed14090c3616e830d05b53f362d685f09f970ba409e8d5706253f262c7843a9f8f0ba44e44fc58b1e14bc2ee4d578b4a11b432e86610c9e19fc66b8299185609e40ae4a6f8b6e355c2b34a5394de294c1768a6094df0b941798a6e9f8712ac25e85989f8327847dfc2e513a93ef60198f5c9bfb128c6fe4fbb895212ec2cc4fb9996607427bac4a31ee93ede25884bb0b663cda7dac4a9096213f27d9ce4909f92b2e2588327096e0ca45654fb18086032a6f0c03b1bc13ebe27b8fad8b460bcc34e4fab9f0e28e27d4c4a5095a13fa7d3c28b1f4b00dc0de4e219c420bd414c4fa38b721a7c06981849f43016c0f64f9f871614020dfc037037d3e7608882709b3716c42d58c329a5f168c6978d9a8a7312ac25c85389f3739246444d2f89ee392a0afc46d1a5e057a7cccc6f18293e5e0e481cb00a232ca1bacea506e93e56237843b1b3234f27c9c6a308b53e462e2831d05b1057e236813d02bd3e3e04781fc9f1b0d4c6454f8b85ea27227c4cf8905e60bbc5244f8994c20bd451c4f8780b63e1627b8da4955713dc5554d9186fa36427c1c111050609ba709c46d027a384a7c0c11105b13dfe2638f7519113df61e984829ef7134c0de4f798a1e14d27bbc4c91bfa13fa7bac4ad0a693dce09e8d309ee310641d34f6f894a12d42cc4f6d9ec63a327b5c13d0b4634c27b4c5a50b46256a783c4d704423c1a7abcf631ead3d9e09e8e0c9ecb133c268843e9ec7129c25a8534837f134c0df4f61818604226f4c0bf1bd13d7e0f882da9ebb135c0de4f5b940a0bcc4ea4f599952354a7abc4cf0b2d3d561ab83ea9ea70d3c6454f51836608ca7a7c2f31b353d3626b85989e970f9c1f5834f08553d262e58c6505b539d62528e749ac711c46b14f478d6e05c23d9c241048a1eca666c0070012032a317c475082a33320c4c62f03113d061768f41088a31827a2c241047624fa667c2ed199e3cfe66e8f3e9e8716c41aa8c549e830bb465e4f3f85da366a18ac2e7062a196a79ec46d0b75) (ReplayFast.packedGroup 6 0x14fc28189d913be047409e89650b4623f44a349658a02259427a8061161e2a9c4cd8bc69d3f024c0bf4e0b833627842458ce88acf150427a84090ace14742ee4df3801a007c0984daf8b4610041a68dae8f73066c4ed849519d1118623684f70f7211826edc19b105135ae04280b49a7f10ec21f847118dd345626883489a0708245a24ce98336225a634c0391e212a3620484691b192a062d28d0893d716bc63449678812126a46bc44f07c9066e0cd835d201d1a7621c8d9908750b262d1869c84d302ac2998a8c84a7168c79f8d028337066c6b882531db617cc2818477093e0fb420c826919d2235c12082c891af12544b342c99e821254420426991b621ec55a8ff311b1094e1298600824b04944f542539502235c0cd8f210592094c1348dda987b0404085841701a909a66b882690575094e15a8fc7033e30f465e8959088a094a540c8a111af1804245819b1e420b2446b8a80998711e409589b29503331444948d79ae209a42458485113d09a60a483010b5e19946f884791e2e171435c8c8b1f1a3b446b583511906144c7858269097d229e0a485af060219946f885c508e63c5c22d8c8309d20d6c1ed84828ccb069c0d182b08c9f16943278d148593066c54082c90cca229c6618cc505ca330418986610cfe235c24884950afa290c6788a3c99870b9466188bc914f1994172847900de05240b88119114e0c4c32e865f01a618940c3817f017212540498103083a18e44b748a78c722202332c8cb114e19945298a611163168c66948a7998a28e2332c75700de35c40a485af092229746c18ed119160cbc79a84951a7e295a164ca81033635c479782c90cca229c6628fdd091615f42c188bb090e33c445c48a788ca121424584871162229c4568e9f1be5199669d848b198a121445d42c99e5e0b94232819b00de0ad424588911fba3fd4660857d0cba1984332844b0cae19fc34485bb09360b2427983ed04aa0e4c6eccc771c790ba617489c09503273c4f482e508ca122c7fa8cc10cc2112c33f8ab50b75066e0cd8d710a0617cc66788db09222a0429f841f19d3125453b4cdb8b263f5239bc57d1fa9066e0cd882f033611b439b813d114226ec0cf8d608e6f066c39b8a0519b6252a39bcdd91ae2066c09e8737033e32f239bc5c505c23f1c45087390e6e097467485af05aa05ec6f8851503f2067c70585a90bba14cc2978f131866137c5a88f3b89ee252a705c5931bb712444fe4dd9833620bc0cd8fc1185304f466049af8b12378a01fc1d9007d212627b88488337066c390c48b1005066e79089af18523cec7e58d7108ca3764243848b090a126c44f83ed0e421ae42e282c50dda226c0cd83f919e2224c44e85890b5e0c0470585f09bb311943428cd71aa637642458891023e227a6ecc465027a1a1466b816100ae354c08c867f0b8a11c435a8cb7087615f42dc85b70b42111c2798d7d09161a0c33b8893113622741808dd91bb53fc60d381a505a93cee79d8f209f97122c4524f3b9ae2121c2458485113e3cec44d4f718916224a7acc48b10e530a665f8f2e833730a43158fcb03353cee2c98cf09e5f122c44a427d883a09f2793c5930bb93c864f4848b113139de73b8c829a7f0e7c69f4f0b8b5e0c046f882b11b0a0b7a747cd8300453a0626884cf086d389e01881329ae306244f184971ae133be6778d5298d30c0470b825d18d237c26dfccb7051e33c26b8c189112d35162568536988719fc2da4183827a310c0c14d3f883a0cc41e049eb82f23cba4dbc66108963a3a0c4c189136e27aa61ec2e9028232f24f5ccc5139506260c48c3d200626dc418813d1a7e0c643308cd7092a11844fa89ff0ce614fc23789eb07da0d9269fc241129934b620f853e98bb00cc041821b1e1607e261ec9b7114530ee0318f33020d30de2548022833704f40cd4a938b2a0cec21f49b7936e400a546c39b08260f0a53dc1191c81062615a818894bf07c416e49b7936e125c3398ab51a5908ee11d8318936f26dc24b889a936f125c4db4a5985d2224a4dbc51f136d291602680ca936f2d947bf899910e526d673f80b093670ce435b8e7f1d3600f2416c49510590fbe1f78dea935f0bb44aec5a3027a30ea45bc4fb0b6d06260c49004909331742db484189ee13d44b3427d8156042a0c4c189137a062413e848913751eee245889084fb062413e87ba8ff31044793859e8f77123c4dc427d8a7e401c0c4827d0ff226d420f84110f7626dc12280bb1d011fe617289ae84fb062413e8cc513591ece208849e8c9b108429f427d84fa0c045ae461988ee127a13ed00305d206244d682e10b5e37c42a0827d0afa06248038fd9136a14fc2378cf107da107c20889b306ca1eec4db86791c4d182619d8c1484fb062413e84f50b6e1aac33383190482250213ec18904fa19cc4d9427d8312401c4da4189a006401c13e81890c1219cc30c84771db6127c208864d09ea1ecc2cd87f91ae2297c2c190008ff31fe43f085831fb91ece13e8189200e182433986191db611dc24f84110c9a0fb41b286611fea3f7c3f0464d94aa30f43f68a7b01763cea30cc6730c3211a427a864d0f663f742db884114be1aa408f8f588f67160c42a8cbf14bd193633986190a7e11bc1f6841f06ca19847fa87e10c9a210230cca55197e2122304ca590c120b947ee86291fea)))) (q (q (ReplayFast.packedGroup 6 0x2fba01ec111007a2f0c15c867d0672091c18e850305aa07c40f981731cf2029c6418f9105b2172c2fd4173800e004c09b817282232f0c15b82b90cfa0ce4037824704fa11e40c5811102e605c40a1826f094e12bc25a871b18ee0d2411480091cf104460378247067219f415c8bc30316042c20b8101007a394415b827d08f2044460e84a7095e13fc726839506a63c3409b418b814e3234314403d90fe19f419c806f048e09f401e80a7031608b45e182b705720c744d4864f126224545178a132062123c51985f51f5e28d2498c06f08f23fb42fc84210bee042467380b9069624c4506848f141124c65078931122628445188a2b05de0fcc796493188be123c50a8917202e28dc17790148c9f22b42488a22845b19f45e1803d048e01bc13e833910fe029c15b831d045a26a42818a3d1262295c3278a8a8c5301bc23c817302e2050c799422d856e2f0c18e89a90a06123449c8a430c5229720c5c50312f612344b7403d856e0ae443f824700de040408580b9084235b40c582b9045a35b403782470216105c2108101056e21fc5f98e5f056e05cc0e4806f08f205c40a18d4702e6091c15c81010cfa2f0c6b6810b17ea0df461e8229007a38ba61ecc3d1ef52fd61ca8c7704b52fce2fa831d0a9e2fd448d8923127a0bc45f94d6d848e01bc0808e5f1ad92fd67c48bf397e62f442ab8bf4845b01bc123810b0842040405c8bc3056e0ae443f867d04fa11e47ba8d6d02e6351c0b88143031608b44ba8c3d801230f2116c22d0392096a116c37d1efe00f4717822c8317062c47b4f7580de091c08082b91cbd3d867bf823292af043c0be418b92b2255c0c5895e9eb3121446fc4870916237a73cc06f187a39440fe4bef8112400243fc48b00de0ce4123827d090e121446f471b80de13fc73c4339867219f60d081a3096612ac037824709fe096c38d4339978601bc6c1824704fa11e419c80a701423ccc1978173028e04b415b897510fe1ae45f7867d1bde3d847cb8f9b1eb13d8612380a108f201bc0b9812d014e051c4ba827d0d722fbc33e8def056e19344a58f971f3537be1158c638bba31142e181fc90ff01bc123864d04fa21fc450824700de09f443f864d092a125c54743f1891622741f8889a91c7105c7b0487f890e122c24488e2867301bc6c1824704fa11e4080887f05720ce48008089065e25d4119850f0a6a0cdc7ba8c89072925d663b81bd099a0e5219cc06f08f20ce4768812b087a3ddc73c487f80de091c085841708420fb408084790d72330c69d80b91b060adc0de82330452318c0448e510bea008c0a3804d1f36250c7b4887f11ee25fc4ba82f51bdd21fe478887f0916221243fc2f5091637bc43f4f9b9f36096a5f7c06f08f20e441ca80f109fe13945f7503188be11945174a0f8b4616945074c37834230dc0de502f805a40b626681bc9e8f11cc0958f46a05734741e84fa585223e9272fce5f006e3dec0de822f094a40a604481fca04f03945514ff9808601cc00480ce97b32f647fc4e5b8b96396a804c44508920daa685c4731a1526ce23889b284a7261c2818f2904a5262e4c3893f04963d1427b898b16a2345e79485008337177c0cd8d170bf9066e29f85df0bf2261c0cd898908421054129c7b5049e09144c5419b8bf2261c29f83ed08de168c23484f504a620741b286bb0cb626142e2900911f6066c17687b5048a3182804c14502ee402455c84830bce0f4c2a1898c84a714fc1f6846f0b46094c1b288fb0d76196c4c28cd513060bac2f38543131a106471287b482b3056449f4ee18a2e07ea66fcee119be196a812c677079d1cde08c873687cf0f8c1f383570195408e1468f5c97b3408c5ec820d15d9408e109820f15c53fe65d08ff917b12cbe59a8b09085e2cba810ccb31c09407e28b81f69bbb19dc0698ddca03b043c098501b861e1ee280cc5af0be13bd60628ef4a02f04f40a08835056e283280ac5e3089a1aea809c145032940460908ad0931740444ca461da02626544c585031312100427a8daf131a106430e50139e5617cc4c9461d9312262c29f861d131d40464c6854f0a862d52804c2e105ce30c44c250078a1e32627c7c5f7132a345e2d19007131e14fc68b8673082226244c68e0389ea36f470186ba9a2f17e44c99007131e3e3c4c5851f110e14ec4c58d170f69401e2fc848f13253e3e6968f2b8926262a68bc0b31a2d3c862a18afa9d8305e47904de38b56378a0b9c4791e55052e0b9814a8a3314647c74e0388d2380a74bc4651d8137961fe8de49b1f007c74b4cd988d2363a624cff119b1303e1ce851a93f702ec4fd4c0d99ba034c6244c0b981e30342a98c0a89d713ac6584a4581122912800c22f1ef608a27fcc21115bd3f2e21a8fca9fe733240df85dc9eab0e6c7aa4ddb8812376a683c13d1a0d3f2e6d083c4830f02ec0c344e789ce16ca6a9c4651aa53f062c785dc9e830e7c0484f3f881a126a797cc09179608145ee4f2184ce2fda789c39b07cd3c4629985dc85d30b94174433d867a10e26c6c0790a02096a53dc46509ea259c204868514f63632785c39d03f12bfe12184f715fd377605d8ddc9c17099c08b4965958e2ea40ea8bb88f7325943dc8edb1c15376e1fc8a649a0b051c682435586aa116a6b8c4fb0b7533a627b8d5492cb376c674819b1ae2382c3dc85f3083e) (q (ReplayFast.packedGroup 6 0x3c23883250872008421b8593026215f408c801d1a561d143c186d30dfe02bc04b80b115ad1d1619385f31e2a1d143a6864b0cbe344a3a2c3270be63c543a28c2d0e991bfe3c180af13ed1bc632d872d0e66121424584650e121b0c23883f91e7e337c34287110cfe1bc4244870c8de31194192800f00420c9c00e8017087210dc2be8593133e04c478a86f28cb71ccc3968ce719de0c9437f84731a7610e421b81190afa1dbc23283f90cb6267c2db84f50e8e326c66f87728cb7003c010801d002e1a7c3508cdd0c96196c24587110de2326c61686f28edf339c67783250dfe11cc21b857d0872046469d8cc90ede1d143008c9b0b6e1d34350864b18591bfe6648cef0e721bfc24586d48dff29ec24586fe99df3324677877b001e008400e801709161bd2677c491090a33243854ce78c063326192800f004233246778ce71a7a3054147813099f30c9400780211a7a30542c9813099df17cc5de8ce799ce123c39a4ce78be61cf2664c4b7096215243998b7b96f6150c5b34b7b8ee613d47da8b6295f32dec57c854301761b4a64dc32708e63c521dfcd3d19923052057c325001e0ca400e841b0bfa0f041df8533015d30761fe846909ea0d3460e469981761a62646c5c518c131ee239843898c305dc7154b4996922caa61eccef02fd30be2d78600984f085477f4c25877202c260ecde51ab52a5e1458c1b0451252606d8a96905720ac40c805d129120ae02d805f1055195617885a70caa359a603c4f5059117962f28cf8853b04fc2d282eb062a0a7418b4bf38d661adc038467980ba13d42058d090d4e1aa462b8ca917e5162e1b2867884c3162c1304bfd89ea2dea32ac655027e30ba0c3c3fd030d179666e85e4830f0bb40c34acd8ce610841908d48830f0f3c0c34699812e2b32336ce9b1c9d184e02e8dc88b0f31ec81042d785ae0b7a116c575045915be1db8e088983119c1ccc13f1a9d05b60b6816708b50d8e0a08c25053109260e58ef7039212c4003839884170074010817d1c55009e68180271655048e1dc8d90804f009c0ff8c6b16bd04362398436804f14746818b2b041600cc5a28205169607fc0db8f091e0e09cc5b18b6917fa2c2c1408b590ade0434013842f098207fc1908249064619b430986990246125c2c3424986c609245514bfd83fe00cc5fac28b036d0c8e01383228417082c56b4b499a062d925a1c0b315ad2b6e0178e088f172d141038b2a81331e2c04c809b0f0d1e2e3c580951015082e5b2820b16892b565a58ad704062d12569c1ff0a75181e2178027021a15bc13c86068d6b1ad4108820b16851ad65a4820316a519f656a8adb040a2b4a0f6c13d08da13d4205805d03da19f214ec6b505392fce804867c8d6b04fc6ab462d827e1ad21e7c62d0cf602ec2a183ce97df046474f43f79baa12046e243d1869a0fdc1e84bed88be17062bf85a31af109862e0826087bf343418185cb08b20f7c0c94bc385a236d25dfc12f13652e9600880b0974312040c74b9985aa0b6c0bc8ed88c8314cc6f344db87b2153a250c4d71f49010631b86410082128426d496597322e2c0ee8964973306a40f18964932b072c77d8fcc8c3f13dc30f499187fa350a4c7c1191fa9020604080b0922724ec489498d834e069416f498b83121e923d7cf45130e08dc11e87ae9227244c48b49898116033a49dc5810b0624ea4c2cad501b22a824c1cf9704b50ba6174890305c62412489c57f122523ee0a386a4903b128c6a2461d8c3a1f1a1bbc37700920d6a3dacfd91fee27fa337c1431a0918762bf8e44831b06347be425382b226420cdc4f71f4105664c686731312066c40e898b1326123c4c7846f02b1066e129819b0f69094e76d861c833719bc4c18f8f130e23ec2f9899505d6066c1298988833709140cd898f08be13d463048fb8cde260c23b8f8f130e127c1f689930bfa3cac24781890ce633f44c788fb13121ed41b289a1048a19844c282e3062119be23b898d0ce633f433789890f6a017c49f498d9e56264c4c5c5f30bf2262a337c477093e0fb43398cfd082226243da898d08d213d41a6836b0cde19c466e86911732264c2f985f9132a261c2a182450ad52e662e98dbd132a17dc5198987031223ea5c8c3710a012c6e58d8c2717f6154c5fe4b1b97fe300c2af8c0695172a2c72c8e57177d2a2e5c98ba1040a2e4252ec0c51da519260ba818e8c6b019c03681b18046320c7af419980c601bc0b48e04800b0ff470740038006190c0d88001000a0662001c6350c92000a504ca091f2d295e0a28ab89487150c8158dbc947b367c25f43df87be17c2519c47702a216bc18290131972127c22d83d7157528c602981cc945f1adc34e4a2b8d6e3e52511c0a5015a008a50acf65087e10ec1de84711b9928462728c78941f0e9428d8481012124e622982ad12710b1e5ae82c7168928261568c9a92f707fc125496f899a139427f4939839e0744028845a92630044004807490ff0874780427796562d2c0e98b3884eb09d458a8ba504f22e6213ac275163609dc591427584f609d45f6471b802200240384387870e140233ec46b1a350e4623c832f0046019c1c8464f85ea31ca314c1470182063a19cc06f08f20cc465b841d19860e44093832f0146369a144c5a71c4109f626a8dcc845b0a2460e418b8026006406741118012) (ReplayFast.packedGroup 6 0xc8e26283228b9b17342f041898ba6062236ecacb00411b6e5c680208db300b481146d584423c22367c2271d691b360478fe08c4f189c01046c798f212b464c46c388d235c2360c46d1c510a260a082888d3305ec7a4465b88c6259a2f0c5ab135d0f462f08d1d07a118c60a28ed1135118ae2e68de28c2700dc5fa45e588ee180a184c31d061117062f784da8b2f165c2e08b9503b62ea22e0c1d703a62f822cbcbb9176607845c544499c3e11220d7c4c3035d1136763844d0aae156c5bc444d96a6154c5a8406d88f201b40b84449832605d40fa4335878610a419a83c487fb0d741ad43cf894e35ca069c2f9018a39ea057c2e70625008605780210e5902be06980af03110cb627b8b7c804300841c7415b84b60e52010c0af0e6612dc25d84b1095200842cb815b0c9a1ac42fb8fb50a922afc25484b70a6a2dfc76382470e3d056e25d80af0952008419285971a7a04645de857d01a6060439984b7003a12c400b80cd0bee15240ad86c501760ff4381415b81a61ccc1f6832d0836056c36686d308d213d437585a31885056e1e787730dc611a40ad43cf8176290c1e784491c190cb637780d3015e1ccc196813d089a383424a86310b821de43608db6889b125c367432d892a1b72010c0af01a6060439984b7003a12c400b8021171e033419686cf017617dc3c285491e410cb62fb873301a602bc010832d0afe12dc25884a90a9219cc5c185c10a6a147c5c0432d971e0c9460a87c707fa11343a485f7056e1dfc36f83cf1ecd00861928c1501a61bbc057873300420adc1968749089b1afc2fb877e865b1bbc39980d3015e008415b845f065a0d342f2874f0b4a0504226862b1a9a17dc3c245e58afe17dc39984b70962152455f8b82865b1d1c2fb86bf0ee500861928c15001e0084099832d0db617943b6811d16250cb61928c15065a196c422800f004204cc7da84f507ea1a643ba86df027a1ac430987c68d6312dc25486e68d3315fc370811d161d196e7da8ffe865b0c9460a865b0daa0c941968b708cb7003c0108133064a1a642bf832d0cb61b8234cc3a9096e12a43be85351f6a343a2e0c5430ef102be057838f8dde122c39c418799ba36f2057c4b7096217cc2a480af01a60604399801d002e17e43b585430f72033436580bb15f502be0698733015e0c3c38887b9030e1b0a057c0d3061e12dc258854909320604399800f003a005c3dc80cd071e02bc05885c10da61a6437f45c1830e1b121c7c30f0f723ed457c84f50ee6061c36640ed812a03b2069c6c701a6170436c86f9071e1d6437e8cf90eaa0474007802102661ccc358875d096e12c42a486f28dfb170406986f9092e1d6a358c5f3064a1d6c247875508de34f460a828f0de91706392871519aa1c540bb801d002e170438686b10e2a05dc3858767092e1bf22e0c7330e2a170422c8b8f1d3233cc5bd470d819e39c2358c71502ee1c2c35890048e1334f41478c148d631c542e08459096e12c418186b08b831c54686871502ee1c2c7db845d08de1c2467f8c310ece1d8c3b582e10b811c267db846f061e1c540bb870b0e191b1e38a81450d8e1c24392847719aa3eda392c38f0e711c2638a89a10d8f1c541c780d30eb21b1c2f9875b177a123c3aa46c78e66034c3ae8543096e12c42a4814508ee3cdc25d85b3064a1c2436386f91a7a12443aa4709828a11dc79b82ab03211b1e36387511f6a2ff2375c6bb1b791b1e28186730d8e338c3848adc871f1c5437580d3071e1ca2148c437052210e21cacbd9127d0e3e17c8c8d1a02126425b84b10d6217ea07ac325064e0e3c07a83948deb0c94007802102623eec21e46eb8e2a1bd424c86eb191a17fa386c70d0efe123c3c2470d8e5a334439245e58bca1db2375c5cb18c11b9e60986e70dd51c2e1948bb48e131be404b87528e072afc58346f581a61ca2378c4f91ab51bae1928329083e0f02162c1771ce1034e377848b01a5082e23c8325064e1dba069c73901a61ccc0078021003a005c10586eb058a11b437886f519f217dc3868325182a15f423787110b4636f435d867f093e124c2da870308363b0a378c0d30416125c37885f90ef91bc637884970e66034c10586eb058a11b41928c1519f215f43c285431a451bc62fb80d28dd717e45de87090dab125c3be42c58dbe1b5467c84970dc1082e21684bb0952082c2e985970afe034c39984b70962125c2fb82c48417003c2168021041604cc06986eb0de21b8408e85f70e6612dc25885490f0a1bce2a18b108de317e406946eb8bf21c32105c20b01a50b162a487110a862e0a105c4bb0bf211dc16284b7056e17dc2e88fb7028a082a373c0ab0a6d196e08e8b0c8bcb15fc3b840d38cb61cb4399800f00420c9c00e80170bca122c1fc86eb0de6034c36a84791e2a337c38840d3801e0084399872d0cb61794245801d002e0fe437586f308ca0c9c24d8cdf0d061c4406985af19da1b9c0a88c8b090a1bd2375c46509361a1433f8ce90dd5179632d85e5171e1ce22f2c65b0de21794248870b0f06123438145e58de21cb439987450e121c2c3618325182a34f425d84a90e9a09142f9871105ce17923a2c6f10e5a1d143e3877b048a0c543bf84970be61df23c1c475064a0c9c20d876f9e320e3a3a2c7450c060c9425d84a91a7a30543a6c28f0b311d1632d872d0de2))) (q (ReplayFast.packedGroup 6 0x1934696853f0832147c420851f0b0216dc34f8cdd1b7a125c46e415f8bd634b432685f904e6282429f841907da17dc237858102be147c4bb8a8914ee12ec39e8fe70d4e315c3618a9f109d057e326846f0a7e34b42fb85f904e6282447c83210bd6160452186db0976256c37080fb0d6e1a5408c8057056e2f1c1198bd90d66208447f85a102bd256e326846f1a5a09cc25d85f70bf228243788321134e3f6c4b648f98bee19342378d2d04e612ec2fc86f11486282436d853f08320c8415f8a2b12861a044c1873c8d03269c4b689791ed2256c47c846909ea1a024d3c4f717ce2b240ef8baa92ef148428f89a68de311bc6ff85c70e611b0e23580610de117ae29f84190bee34b42fc864d0bd62a4453a8a870b461bac33f86c312e117ae32685f91a5a17dc29f841904e6282428085eb048e25ae2a7844c8bd725ac0ac85f91a5a09cc2f5864d14120c844bb49818d9a120a4bbc9771a322f624bbccf517b117ae29f841908de19346378e9b0bd634f460a84b50ae61d6a4b5c53f083217dc2fc864d157e26044bb8daf12d52afe326846f1a5a09cc25d85010bf2282427b8a9f02b2148c0d58baa953f1934280853f08de091c11980fb056e260a25dce9b09763d7469f4a4389563f0c3984a2b863a18c2504c46f1eda3a0439849e788ee05140b84989809e120c22c8988937309bc13a49af9caa08a449f499f806640b24b9c1a7034209d24b3c25b151624fa4a2cbdd04022f2a4a1c47302d628ba49dc473127339fc6b545718ae216ca0ccc16f033123c677b8ef1020107460e888e3800e004405a48c9889e1144278486d8b8a0b72422cb2b107b2d141008b4a864f0c9c19483e3004120661318c7e902b1b648118f0f02011f465d7820117611e16334801900123a1421f84711c111e0e67a8a148eff3d6c486477d929e20644ae88f0826f003400f81368ef7004c00381368ef311cc33647759ffa26e23b9c1f51c3e02340c7466d9b2619b421b4771891628e23b7c50918951db6005811519291dae26b8e1a8ecf06ac47b4763823611b461e475d894636c23adc669203a39923acc993047a1f423aac28d1d651d4e17d84ff0c7616b46f8475185f62d723a7ceaf03ae077454f474d893e17ea3a4c31f16b91d1e6598ef28e8b12bc640474185aa399c16d473d92e6147c4c0473b8b8a3c4239cc4a703791cd64a1894505e2253a37cc6f912851cce15c80788caf0b8c688865706251ad62aa855d16a507de0fc8e2303ee05ec241467d8d6a19f234cc1f70d3207e2296c52d07891cc660a8c8f1fa90d9e235867119ae0d9a057c303015d1cbe04480ce81c3038457a472d81ca2b62394c00706911c962518efc85530aa422d440599061a8c70543ff87fe10244f343ff87fe10143e1471f88de3a12163c2c716b11c360038dc28e17122441746fd8a021132334c0091b6517ae7a68f988b3332cc15841918b32125c2cc8191091222820c8c5f70322225a2ccc5bf0b32228a2e4ca090561171e26584c9086d16660c88599091617dc2df8a028b3316fc4f14585801601d20c8c5bf032226f424b8891032317ac37e84810322375438685cb0312160443285c70e163e742c282e10b7e172423e8b5916d20b1c24985e9086610d42cc88691d0213241e2866908991c3624b86fc8e1712040c88dd50e162c2c386811b0b96204c17288268e1b12040c88dd50dfa062442f4585890206446ea870b0dfa16fc2e581350e1a166c2c2470d8e1a39a440a82e5107916162c28b230242047c40482e50ffd1c562df86028e1b2324172886c8e171bf40c481910e1612046ea86fd0b96125c432470b890206446ea85bf0b96171c172870b1f3a1c342cd893b16d11c362398ca08e170b9424081911baa05242d782e10b7e0c3c158870b16d2166c2398a088e1715f449d8e3d0e0711cc174cc77086d064617482e1090206440a2830f05790ba62e582e88dfb172c2df89d70dfa0b942f5c5eb16b91bf637e85bf121d1bfe1148e5513251bf62408dd5061e17ac0c881450579195e32b865c8df3253c17a88f08de70dfc6d146ef85423bea373c02f1a291b8e1ae80788daf0a9c77846c58a121532358c5ef0bf918460ff824e897731bc25084368953128c252854a802f005c00e80ca88b30f74241405f80be2b021c7c4c90b390b3e61f8306859b0b3c16643258b563242112c2450f9102be0bb8e1480e700841928329096e12c4254838f00e602bc39884110c4e0f04339872f09fa17cc2fb84f50d6214dc22c822516a102be039838f0be61cf428f84a9096e0ea429a838f0042003c00e84b10dde1b8c20c84150d8a02c439784fd012e13d4579407380420e3c1938329096e12c42a583e3082a1cbc36d86c5015e1b5c02e8017001e01cc25484fd09ea2a9a057c38f015e1cb40108327065212dc258854b07c6104439885f9177a123439a40af8dce1844331838f0db61d0425b84b1002e007436e80cb097612a437784970e76323405787288dcf0e3c36d8021064e0ca425b84b10a960f8c20887310d8a1b7405c8c350ddd03b611e80ec8dc70084193832907c612c42548ed70e621b8c5c784fd18ce1cba371c7310dde003c00e86c50162101c04b8af088b31cb412286c48223116449c407f80fe0442303c46d1c8d131626286068dc311bc51546df80ca238a2f0c21d18f9) (q (ReplayFast.packedGroup 6 0xb8433f8ff11a12149c48c42ff825a3fec2c98c450c2e162c237843719b604bc3ee82ff1c12140c3fa84950f891fd6122829d092a27122c5c12d0be61fd409685f31a5a1f347fd812d0be6164c67886170b16112c4b647f5892a27da30bc7f50c2e34ac41347f58c2e333c409812d1ff61f74416452784c2336c097859308de31144c6852702f6320c2d883591f251f760bb898c8fb71efc33c89ce8c2f04b42f988328897102c3ee418b8fea34ac3ed412d861e04b424b86170bfa062c3dc88ff121d062e18785fd0c2e04b424b818b150e23442254617892e04b418785fd0c2e1ee448785af08de05444f8845a8c2f04b41878a87031614fc24b85fd0b5e11bc3c687e1197e1eac0a88616929300d461243e9864e0fa2468c8ff14651f6619086028f971b0c468463588e628a2091c035024516567f886348493068c12443df80ae2592096c30f025a0f7c3dc83ef892e243a1efc12d150e262c662895a825b11bc18783df028a3d1c1f78d2d0c9a1a7409682ba87df2a1c24b87ca87bf125c0c989cb031616544eb4193892e20c20c5c18b19aa14fc18781931a5a193420c87b90bfa1c1c2a08497126624bc1f7893683272a1c0c987ca83170c3c1ef818b0fb21ee448747d9950e1f621efc1930c9a062c0c483038a0223d45b142df800e07220c9ca87031606243d1418b861e062c4d085fc83170c3c0c583df0bf9062e29f846f0f66107c2fe818b032504e609c898501be25220c9c5cb02ee3354686830303263a240a7872f05bd2a2623782330456020c4da461787ee3754182845b02ea185c0ca4a8781ae0c3c1228a7f84a22d2a4c7c32f072d182604289b48b3311b45b682ed0afa263c62042d788de3a1c38f862b0c1205e40a682d70b6216623eec46f1fad1f663d58cc50fa9112e3f087ab05ca3fd47ee8cc10cc215f424a844b0cfe30543f98d0906621fb239bc4f508d20da21f9c7e30fb20fcc3ee459588de18b43308d128b1713dc6a886610cfe390439b85b687e70fcc37543bf9b260efa0c5c30302ee172c2ca8d3503150fce23783f506c90fbe1f9846f0b160fba53bc4830d9a0b6a4c6c5c50b263c9c1d98c148b2b05dc2e58483073a0e7c181898d18c211bc53b8d9d0046065c0278c551d6e165430443df82ee0f7a27ec5c709f929de097833c94eb106c53a43918662330c20d8d39010a0e4253accb717de34e252fc1271d8117ae2f5823a93e30c140a8850307ee31d40ca41538b8a054c4f843558b620d52521c4bf0b1e0cec0864a3d88e63c5478b85af0292267c18284e90cca0ad451e86950a9a0f841ab8c39189a31b4095843a947b05242e44a3798663c9a518c2450f990b5e62782d7097d28ae6078c9d087528a6095833c944f0b5473582da9443320c28949ff9f8e30a20c5c18b18711a5665785128c53313c51e444385d631ca189ccd30626112c2218d408a1b3a04286443d828a33940bb85c513fe18a42418695074d0cde19b843c943b0edc1194a0d88a6063a504c1f304551fc604d87f0940301cc01149ff818a295a4fec7cf0fa635943ef49f19afe30ca4efc4e918a1017e205805e8a63116c6598a3082a7054c3518c8314bd14ae298852a93a7054418285af05060ac24e3c4111af5269e5858b5f085e2da2191cb5f16160c8c5b4499f8b5e0c1438a499789be3a4c31d47158e2a17c24c9cb3716a207745504983805224c4058474f8e9e2ce24bcc22b133e08ba4bbc013028638124b8c22b1f7a08ba485c42d1215245e257891692b7125c3d54955996631e248bc4b50a99242e09087748193381c064802291ff11dc18283f72026140c63a8f1491f3090c572461787b22aea2f5cd5d02fd12ee30b88df097617ac2f98cd11401185e30b88f919aa271a47cc8df097617ac2f98a01199e242a30bc8df097617ac2f988f91401061e0c3861691f334ac4e948df8d86277a223c4471b59237674e822a909f148c4c94841807a2b323adc00717491b0e36185f90eb5208601682288eb71d6c4ff44279e96109a1ccccd7073111f623e847f05b11b0e4fe86c311bd1d6e361873d892627c237ec55917ad1b0e44f84bb0ce6125c2fc900f14fd0f462a183d08d6f168c70144bb897627f234ac4b900451a060568f508c9f0fe481245eb892e27fa292c0a31a6d12ee245889e85230ee4119415f8c9a11bc696815f052212ea0afc32102bd0e561ca852312e10e562928840851f1be45ae415f82be34b42fc846f051e39fc1ca85710a762f6432782b31f2d15c6119857104510e56237828f0d6e39fc32685011a5a17e412d89af072a08cc2b8ce811ef10e5629d8394851f19346968f950d2a17ac29f84190bf215c41478f6f0d010a3e3268d2d1f2a0a3c34a45718c9a34b47ca86950bd616542b88dc300ed15c629f84190bee128c34a85950c9a14040af846f0ae2250234ac46f0a7e10642fb8d2d0c9a1cc425184a50a923a0432686fc852331bc14846819bee1d6a327c9970926264a2f5c46f0a7e17dc36d864d0bf234b415c8a4314561bc4504815f083212ec19082b7128617ac51b8a290a3e1a022f5c6f1141217ac48b8a27143e28b43278a0c8bd711bc25d853f07da17ac2498dbd143a0d9435d45eb92aa288428f89a68ae3096c0888587055e15c20afc64d1a5a09cc0af85eb0bf21bc45048493108230020afc15f0bd6) (ReplayFast.packedGroup 6 0x64c0498497056e272c2f5c2f50bcf0c745ae43cb8bfa20cc1e5829d02be1f321e5c29d0126179c29f83cb082a1bc45b1849709ea2a0a2f3c4770f660f2e06b818101a227ec57b419f8f721f1a049c093079617e40cf89ba8b1735fc6b7419f81260f2c2fc890d033e024c1e585f90b16046c17e83211b2e179c3e48a5d140a252c4fc846d0b4613dc7258dbc8bcf055c5858b4b026200c401585dfa04e2b5a1f7c5c505f205dc16c8cff1cde114c6c48e848797149c0cf42618a862772049c19f06d60f2c1f7809304c1170624786c28897057c7ea871f0cd21c34067814a8127125c049427f8922112a049c29d140e162c17e8d9702a2065466a81570e3e3dbc814857d023611b470c86a10c4a192c0bf827f012606a419086fe8b17055c15f444b82be1b0a220c0c913c50f462a78b6686d7032424b89e2833f067c1b583d10882243415b89bb140a112c72889d4889735944e44441833e0dac11c43d1833e20bc1b5c44b0881063627a84690816168c1e886eb069a063433880df06d5112e096844b08ee127c1f685f90192162c4ee87b30b3312544ed458b8a8636f435d86bd0ce219ec349858b13b219343e0861f128d162e2a18daf183a276c76d87c0889717e40f644418bf2054a1e6ccb700e90c663ab874b0f0235943a1431199061d0214ec4910d85067e0cf829d03250c3e06489b0853b0adc2fe419f833e0a744e48a05137635944ea429d853a067c4178e5112190a760cf8239819227820cfc19f044a08e424b89ca847308e4130c497137908e66b2849713ad089624b8a06840720944118d65104d07b606489e4833f067c2fe815f0b361b0c5b48583122615fc7288834833f17f41f782f902ee39441628cff1b2e114c0a787410e5e1ecc41641539052032624580c90406067c09e8cc11f7e0c4411281ed02a627aa112c29d0192080c187819f027a054c23687b919820bb452989ab0ff6025411c84910ec6357c25d8a350232164c6228a1515ad07b6064820313fe067e245819e82a7122c101819f053a112c064830f08821ee411282e11f9e3efc7f885bf00e61f240f689e902a604b212ec4950afa1cec4f9415384ba09847938bbf08e2054a112c19f061e032410187b9027a089465e419f833e0f32188c0c913760324187819f06221ee44864311833e080c23680c9079a04f41128d60833f122c064819f025a1104064830f0622267c14e844b0b7e3c9c28e85410632198c3498f3b0ad1149e0ab82c28897080c0ab8ffa8883080c0ab830f0581080e24582028607122448742038606080c80d80c90f910fce510854c879b032448642038192080c48643038192035c1878fef14fd0bae01080c50db9080e18182ea840307fc10082031656387456b4317812a1fc2189ce0904650bae24582eb01920c3c18b8cd5062628f409643778b8e13fa18bc317019227241758377079a34ec09643cd81920f2e24b8a0286ef03244dd865713a90c5e17580c913422812189c0c914090c460648ee6860703242ef8ee685ff150c32742eb89160324417429d8192400a11dc3f5031b13d4347418b879e3a92097cc3b02110326064812d892212ea064c0c9199e0324695812f0a0604b40c687be825f062c064812d031a34ac09787a7123e247465a8daf124104be0648d2b0bbe063409788b105c21efc36d87270c61062e064812d0bbe06340978d2b1db611bc3d983f2825b03240c6812d1a56062c7ef84950cbe189453a89d083170324695818d0896273a064c12d0be60c3c06487b9031a0a7411d87e31fba12542be8cf1031508ee14e812d1fbe125432f823b13ed0a7618780c90f72063414e87ef0fc60b947fa89b71981032609682eb0192140c18140c985d604b418982ff025e04b423781450be614fc7a383ed1f2a049c18b8ef50da21fbc36983650192198480982e114620c4218bc12f0a7e0fb409685f3028a3d1c237842513da00841b286610e7e253c4d4824118bd0c4e175812d025e3b6c181c5f30f9906361898ccf0606140c18b818d0f450c0e1898ccf031a0c0a18bc313031a333c24a8909048a0c6432f8625025a29d4189844b199e0634483431385d604b42f9830f031a0bfc3dc87cc85ff17cc48842eb848a04b42f98319092a197c4fb862514ea04b42f9829d889627b211dc62514e9063609685c5025e11bc646814502ee335465d8a5713423d1c241853f05c202e42e0818d01160fb411d83cb074e262433983ad075e116c21b857d0b123a942d0844d046a0c5c7f2865d088211a433b83cd116229f211dc4ad097212d42d9845b009e0ddc747412f8c2e162c69585990476241411d846f025a3fec66d81190c2e162c14e8d2b0b2633e409786b919e2140c4e081511afe0bac0ac87b70bd50bae13087271ade28da097c6170b163fec0968cdb025e04642c98cf905d61cc425582ff13520b8418942ff8476185c2c58d2b0b461f6a175c23b0c2e162c69585a31a5a1f6a11dc6170b1616647fd812d19b604bc08c859319f211bc62282ff04760bac2938d630626143c1708cea85d704b47fd82ff08de336c08c86170b160a742cc8902853b168c236829d05d618b472386bb0c16179c355855b1e79149e12e82610e26054a11dc2ff08de04b47fd8593086e311426886170b1616642d18cdb023233e4651873b02b208ec1898cd10cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x2b5c109878b16ca143c7408536812f07fc1df846f1faa32847b785731b423aac0fb8ae0812b03244d881570236025409a8b0a812b07fc1df836b02be025429d80b3012d02560ab811b06d6057c0ff83bf0a7e02543348dbb013607fc1df80991829026e0ab81ff0cd236ec7b78da11f96388c5704099876e025e1908bd8812b11bc69e83b7162a2c8419e820f0426082458c8ad107022c5a049c0991376026c09082b70242025c04a809b0132024c00281ff0632124407286c3035611cc336831d02a62e6c7c4812c82a711cc0a28fb70c6103964af8d6512b1025e04a809b0132024c0028153012e0adc090409783fe039404b87790539025e14e84730b8a07fc04b8321127203b60ff8192812f39442e280ed063a3fc419c85011f163b2404b40ed8c6a1c5c38c88f7067203b411b892d047624d2072c83709221b0c1f785eb102d0256090809b056e039404c8093012a1afc505409581ca054c090809b0132024c002809503023e242d186bf1472303466586590d3e188c222817f04f216e20c0c5c5012a06040ff8491047a1b0c23981831f161d220c1ceab15c5025604a81818bd61f4a072c12101360adc04c800501ca0c5c0ff80b30242026c0c0891509221b0c3bc876715bd060604c8005062e07fc05981210136024c72881811416284c178831d15cd060604c809b000a0c5c0ff80b3053a026404d81211ca2024c00281ff0ef227246b2818112bd039604d8121056e048404d8099012603943d48e5113f9039604c89bb000a024c04c809b0242054c04a81ff01ca246c6b2849112461b0c2e284730ef223dc0d58eab15bd0396090809b0132024c00281ff028a39444e48d6509221b0c23986350ef2257c072818183562b7a0a9c0990bf504b64918d651235048604c882e81db104c1cd8e771a6903967558df51741026e11c80998126001407285f9025a026414e80ed03fe057c059853b0242125c3f9809b1fd1048604a8ad681db11dc3d986731db6125c07687f70d6e1fb2076c477093e0fb43d986bf01da0adc52040999046060404c86c3026a166c0904099830207fc0af80b3013214ec0a98aec83030a74237815f093e1ecc1f6818101da125c428412d8bf204b414e81ff077e057c0c180b30a76061c24b87ab1266148c04a8aec830f07fc7288bd915c20c7c224418382be11dc0ff86730f66060c24b8759143e08ec516418388ee1ecc3398497030624bc35b8936830711dc3d986731ca20adc0c186b71482359452d41839476359452a412d825a0a72090c1ff0a76048442a8b2502a71484291884c825b057c09681ff0a7602cc40981ff077e054c57082fd19aa054470f8194825b057c0968181892e1e320a9ce8904060be42e7412d812a07fc1df846f02be204c33987b3089637f47b78dff1b4215242268ad7169239fc1c040e5812600140a980e50f72061c0ff8b4281cb04b469685fd08de032407286730f66060a072c46f03fe025429f8ad7077203947554153812600140a981810259061e064809501361f9a0c0c47703fe03241df85fd030e3b6c36d8cb50c9a06040a28ce51e8e09842a780b50d3a049c21e877317462bbc1038bc8830f061c0ff80b308ee0efc127819397b239547408646830f11dc0ff80c90ce61ecc0c1823d049e09842a78bda83071fa435b87e4830324a435b892481db02ec0768ddd0c1d03962eb8c14812728140f685f9044900161298187000a26ec24b85f91379001624b8093000a061c0728183032606043bf895c8327280c08d825d1ed5060e24b829d032617e40c141938bf211bc0ab8d8f0dea046c35f81571ed625742be82e11396125416b89f4830726744eb40e5937e024c0028187140a125c14e85f902be1ff4750846d0ec6036c0728182830f024c00281ed032608e406489b1025a046c09e815701920dac4ae82e10b463a4469881870afa27740cf82f31399067e38f800b003211bc21b8cf90b8a3fc416b85dd0b7a38220c9c00502ae0af204bc31d17e1001604b8093000a064c15b8a051f16179a0c9c005105d025e11c80058126064c2fc81590b1607b40a98097000a082c248819e8417082c06487b9092a1f9a105c14908ee032476d85330c4e1b243eb85a31e9e1aec33f8d0907961f92002c12d000a168c10583d10b31082e0a4839107563d0c06486b9082a3d4c10585ab092a1d7c52784bf0d1a0e847e845998192125453143d1819211a427a8fad1399001623b80050f66168c0648a51181a1a7c3118d0914ea2992002c5a30192150c6e780050d3e188c53a8d0914990eae064849514cd0e4606484951b9e293a04bc159012e04b41c881491e8e11dc24f85cd019217143dc86c90d961f9c30483d10fca109427a8f43186613f42ee8aeb180236641d58bf887a317340a486b91afe12fc0de8c3303e608c21c8c5cd0b8a05240648edb0a66189c39d86c90afa163c2d183910fca11a427a85b50cfe1bac2cc87e8812f04b406b85c5029211dc064849f07a2182456b80970c163ca47a18a6309fa1752305c0d7029203242128d7f06ee2d8c27b849512c50f460ac85330e7619cc3d98b650b1e3ecc5b1855307a116664e38f431f7a12fc1288a088b1707b4064860b0b3219cc2c5460b8b46342434f8db91385166606485988b1703244ec43cb8d72162c1c8c391024e32da0c9c5fd0796) (q (ReplayFast.packedGroup 6 0x35d41e785011e321d4c26684a3098e185c11582331c4e3ccc14986df05a2396a2c2c2fb0b960acc4ca86c3052f1d4415984f70c1e2cfc0e98b33051a0a045be8b5b0afe0a5c4e54303815e0c0c0a082bf007a140419b4303815e1b0c15b81350b0a0cdc24283028b0b1c1c12382fb1fe2140478c8753099a265c78f86df0b510cde27b859b01eb1ed45be40af81ea39440578cd5057e0a141418cff08a610ea07ac0f505660adc3838321066e26640a043378b960bec19b8753099a3c7c71c80e48607220424b897c81eb03d418181410cbe10b621687c8860700f40a0850105f6172c4ca84f705722cfc30781d903a62a9c59980690337408c3814141929612244a640f581ea16140a0819b0f4a23cc12184f70c1d066e331830311ee3e1c3d441418336050427b860f04861ef20cdc5a50cb2195c4a5819b0f91195e2d2848b10e6066c3c9414192b2122c43b413f8e16195a07ac2bf05f6172c4ca81411206198c09f830301e9198e40b848b0ffd05060a08f71139116162c2850082830afc17d85cb132a19640a080f50cbf122c32ec489114503d62d2824705f6252c47e84f713d2369407a85851326076459f46598e4220ba32bc80f0916215a327ce431ee519367438c7f1d09171e4da85708a6b31dc2508438867f171c19f80350a69171e05885e709a214d2040c473021a10ec63b80391b9608a4040822a802f005c36e45a9880a08ca2c6c55f0ac62f5a19bc5010ea6128c19b4081877a0202194cb73167a076c5a740f58b962064238806500d616140d88329004203d46d541b19fe206c22c2c4710b8e1d4a19bc753190e0cda29ac229046607cc29a454b8b1a16a225bc0130b09101605380a1080a3cca193c4b1096e152c193464b997238040ca45e791ba08ca124c7350bcd03060a28d871b2e0654124847f0182031412d81a118ee3ccc0858e6d0845154e2a98be48c17128463b80371d51066603482eb028a06544d480c5096612f42d98198867b182c4d9833d097e1404464464783e21d0231fc4850d8518c633f8a80862731bc18946178156185a216c2431d41047e216811e8c5b032452c404183aa0102305c58f0c15189e69d8778837f0ef40df4625894a28aa311c0190ed9187e3e88b868c2f14ac119460f86422d4208cc1190c8a1b0a0cbcef70392053c0cb460b867e10fa2f5c92b019221ba2eaca5d1139173e27b8e328b7b01cc67b45b9881227622dac63f0d550cde238833688d7128c729436786ce3f7a223c05d08d6111a2c5c5430b15111e2058fdf0cf213d422386608b33123c39e458b88da160c691452781922252291c0c91121112e064889e88931d7c0648700887b2494064886684c309844f2442585e234ba20acdf919d10fee2348c0686cf0d9c33043ef8192226a154c2ab05510f46348856c85db0bb442f43cb8192200a1dfc0c910e50ed6064889883db002c01889b883070ab40f6411f8eea242c08f880281d335bc2bd8c3281c729c40c140dd81c603a406e40e381c62b3a06ecafd01ba2f52075c50f01d61a2a071cae301c62ba2074c0e901b62c02075c5c503ed039e0758abd15c6039c5ea4207973e2bac1038bc487572e6c5e0820715cd0e860238169056e05bc7dc42398472082e5c98abd03c62f5a070c20b01c22af206cc0d9154509e6811803b051a128413c420983fe07e2020c20900810e4602e8aa281c303845ea423d847a2d2a1c0c35d085506be3e080c90f2501060208633035d036656b80d915ed0dae02286a4867300b47ae431997ee34a20dcc1b9036e129471f431793c203244504181905606043c442fd83960724251800703750b8e4f787c507f627ca170c2810af50976008800900ed03ae075825c85af133431d429d92ea11e415f40eb81d61cb2105c20b1582038c54e423d847a2bda04fc0bb10bd0276019803b0789000604e8001013d09e675f8c7b0585097654c80e91581093e1e982cd205108f606f8aa28477083c6004239844a2ab40f28b9e844b07840ef8ac284270d74212420d86ba0d12105c0eb01be2c02101c515042e38b20f6c2af08b506fe2688dcc833f225c44a82e31125064e44b889505ce22920c3cef91149060e5398a7908022a120c0c7c300c21eb205dc793017622720bfccaf0905026604c8a6c825b14643564097812e213c547409b91d6147c47040998a3e29a204bc5210a3e2692002c095000a26ec2fc830e812707fc62285dd1dc22a2a002c005012602540bf80990302055c09a81ff013617642ed80970f0600c41da901d0905025e04c800503fe024c04a817f0302026c0df81570cd2025a072c131203a3e0204dc0950126055c334800503fe039467a8031203a026c7f985c51e7202ce0138b64813707fc5458f0b0166120a04cc005012602540bf811b0136060c58c811b097602640964183812602540bf8180813707fc0c08b19013607fc1078211162a2b446c9876b087d0606190860082ff17e4293415381fa14fa096c1ff1642083c1088205162a404458b80330ed6020c6228f388243083459540e583fe19f45ec8ff301671714770409b9642176c21f8a151b262b441068b148133176c2c18b22812b001404980950bf5025e0b18e54812b055c04a809702be026204bc09502ae025c04cc1350d860474585409783fe055c04b86691b760efc23781ff1656) (ReplayFast.packedGroup 6 0xa5c22d80f58316096a040c2c5010102ee114822b0eb61dbc6bb825a81030c7401285c5057e17e405d82d5144e15d404080ca8177009415f85f90bea1b742e280bb1df6153c3a284a909ce32c431d84e901ea11f416c83e502f204ec2ce8473052e066c0958609046504ee2e28f11188a0874215859504b503d6137800b028606f422d816f04b502ee01285c502760b6415f80f508e63e5c14b817903e617d436e80bb029e04ae23985c50a5e14cc2ed8d1f086e059c0b5812b191e349c0d8414f804a17d415f85f90b8a0b642398f97052e05e47f886dd134608cc2c785891cfe12fc0d8866f06b201540b5848b1ce626ea05dc1f30dba1e4c05d85db043e347c0b58138817711cc0bc85c5003a3fc44d182330b1e162473f89b5097e06c43378f551c9202ec42f413b8c6a0afc01285c5003a03d414b813b0bb6347c7c1816b079e096a09dc473046617744da822d192e32dc25b8d8281eb00942fc80cb8d86124424288a0817702ec57f40af8d861244439402581960c8401280af05f23fc466a81970bee394415f81ed036a009472880af19aa0be415f8cff029e04ec2298197058a17dc0bb80f5035a1b0c11e88310b461184451423d91de216c72e846083db0bac2d441b5804a02bc67f8453036a057c67e8598836b02bc0128e5105f20b1466a819719fe114c0a782bf01ea05dc2cc81ad8606143454440f58f6619cc3978ff905aa0a0c07a418184fe21ca012c0af004a057c3618491028f123c4514025804a032e43984971299009601280cb015e17dc08fc2b301a3126400240cb8196009405785f705661e4c42f88a3027a22942c28890819702bc01282b3056e17dc401809589320252036c3b70521009618e8024807f032c60d8138804b0c8403682b904e602bc0ff85f701a20a0c14582d503e2047c0a3818104b61be45528b4d165a2cec01281ad0c6618dc01f4181839607240e784ed1336014462a41478a0219cc60d8f60823f0a2c15c80af0e6600ac339847500e2171c4cd40d1815e17dc068828e807f2a9401f8b6b0952153c31d862f0301034606880af0bee01b415c814703963bec78281c9039e13b40288c550d86047c14082d5043a113208fc1cb039201440e784ed18aa1d7400384a31dee3c141498255023e06d409c875b0ce60d1c10541b58f12047409f8b08823f3bdc0e481c1114a047c09c875b0ce606d43ff88f50536218a0dac2891125047e3c3811f0f2d051e06880af00da03d40a3846f1faa34f41818285067e07c416a4147815e01b406880f50bee1b0c0a3828d1bc2269a0a3c25b1efe14042f38233006a3f4c2488aa9114a1e4c22f82431322227207ac6730a02096c1468281036606d47ea847d05aa0d1c10e821b0789034603682b9015e17dc399828f0e3611d47d880d1050211f416a8c47093e08747cf896a81a33bc413b406d864203d405782bf0bee1264068829d03da01b43bd8173183604e404a879280db07b405782bf0bee11dc24c806d02e218fc0a38173047907b605782bf01a20a742fb816b00da07b214ec0f508ee0a5c2e341ed8df203d473186c30b3607b463b8b1c83db166c37c82330dce2c7207ac17b075d01b606880af057e11dc0368f9701ea0a5c29f8d3d0ae2048c12d40f5857e02bc23b806d02e2051c0b980d10bee03d409c861c81eb0afc23b81710286051c7cb80171fe203d4280825b043600cc188417380fe032a07ac2bf08ee3e5c6a380f500660a7207ac59b04b63dfc1e785e703da26fc48086bf135901b606880af00da14fc370837f1a7901b615f80d1015e17dc23b859b00da24c44c180f5096e05cc01681bd186e128c25385b311f505ce11982751ec609ba036c2bf02d2034405785f7002e3fc40b9806d19060ebc731802320022fdc169860a8c3b166c30e460b9e5226021d7c0190c8d034605782bf0bee11dc24c87b301a2182c31f83af02d608f231fc0950f21182e05786730a020afc23b87b30bee0ebc0b3816b0c16096c0e581c9039e13b462a877a8c170afc3058fa70946129c2d98976875f02bc15f8477093e18fc1d78297143a34f21d7c63f015e0afc23b87b301a2166c1d781390c3b18745b443af8b3602bc15f8477093e19cc07a83af104240021d7c3af08fa09d463b821d07890ebe16982d109060ebc119802d00ea06f400984a704dd18fe05782bf08ee17dc00b8ff1015a029431f8ce102e118fe05782bf08ee127c33980a5129234f42cd83bb076202b403a801301ea18fc16a822b0e7209ba31fc21b178609d207ac59b0a022aac07a45859e4a32ac2c2463583960724257801304dd16a64d481b304ed16162d186c0815f02bc2fd44f3910a200442e8d0710ed0f3637c877c86070a2c146843a85f7108c0718328844b00ac072401d803a089214bc4730a6a1c0a112c011001200640d8419b8c6a08940cd825a844b18d4239816b11f60f32105cb2f027f0894105411f89ee0a6a057c0af0606047c15c82b30c2e0bec2e589950d860a5c279863f066e04fc2478a46827f117c6aa86a91952375c09f4337917a20347c3879e823f047c0a041d38922220208fc2fb0b9602bc08f82b7132a0c842cd83370ea6133431f8a9516ae2cd40e98b40823f166c09a86c30c7e2a5408f8b12860702bc18182b90c2e16a42c246178d8612144a545a985f6172c40c82471fe2))) (q (ReplayFast.packedGroup 6 0x224a01bc3990d7500ae7d5883e804b13dc206805b0c1e2d3c7cf8aa0803b225417888a4802f10b424580b11d41003e01285f9001e014405d804a801f003c01285f5002e00ac01b8cd505660144065858f0b120bdc12385c50bb601ac040848b12e207cc7f8857d0466029c072801d105e243409e823900ae03ec193840500ca28bc22e8e1081030204035cfbd204600b403581010216140426d844c810325c40f98ff10afa08cc05380e5003a228411c80fb064e12fc20285b1038e0d6427885411d2d007600e8ff10a023c6464384e3064a1a8c6454055879e0e3a028c017006e33540078247004a14cc13480ab102a08ca01bc0370056003c01282bf0b2602ba01bc02b057e003c1468017048e09dc7788f05047100ae0078025006e014415b90230016325c15c8fbd18ee17e418e85db052e11f41e2802a80a30c7401b8025002e00f428085f9056e0ae4728800f048e17142fa8ff117321be40f985db0466029c055827d005611cc2c4858f1286360c21c81671f2e3edc0d884bf06b2015422d8de901e2139c0718c0a806f0c7400b80250bf20ae4728800f048e171400e8037052e3ef4811802d0d86001c080810b0922035420980d2806f003c0128017048e176c15b8ff10bf200f415c8233015600dc0e58efb03923bdc0e786350962004c07a812e806f140412d89430255003e18e800e80570144361400f804a005c12385c50bea17e404082b3056e00ac4a086170c9a11c46228501001e0a8416a821d1c79003e2e28f11188a00dc326845308a2113c238862b1fe20ac4133811d0202042c26d842309e20f4c6198483001e0b44800411d814e04c450a40378c9a11c4112811c8057020431582b70566005c66a8025048e17e42e28f11006e0ab415082af05aa0b6462281f3043e08740bc852f103e070c29884b1038e06c4035847b005638f40a7402b8056047656d843e80d701ac080810b082e3c3a01bc081056e0acc0128017048e1714788811d0c9a3114228845308e20ac42808267025204c401b822504b504a669f8129087d047601285f90d8612442e28f1101a73d644504081802e00942e28f11010205dc0698a76810300942e280810572005c12385f5023a3c9c09a88f102660f3209aca15043e0a0c16a4133804a02042e2811d1e4e005c1238f11026604ec16a413385020a0c322843f0a0204a656d825a823b00942e2808110320ae400b82470bf23c442fa811d02520b54622821f043a23c41498133133600ac0aa810b04b614041e7837482530ae408e86c305020a0c13b81cb1de23c140e484a30269047605d84f28103009400b82470bf2171478882bf007a020409540f588fa1dda040c5c51e22043468f8c45037e01ee01c831280a3012c24581d280972204243887c802f0c8401285f9002e062a01fc28b1a7d005e18e804b002e0a1401285930afa0acc15c85c50bea0b640bb86c30102122c417811d0c9e243200bc31d009600942e2801702ee0b6414082b3032e09da00bc0250b8a00747f88f1100960acc15c85f5007e3c9c00b817308fa0b5410e821f052604a403d81cb1df63bc47828ef700a213b47a58427027e3e340718b3080f736342388353086e07b47d880f500f507b66c681ed02720dfc7668ddf07ca101c17141ed8f7a1f3435f87a282e70a0c1408645087e28546c682df062500fe0128c45004a012c2e2801d1e220acc297803f05aa2a5c1408172807f0094297804b0572171440c801d1e220acc10e81730266266c015803f0f26122c3e441738d8609dc7788f05039204d6394820a8103121419b404b8642012a03fc53312e21cea025c0250bf2062c03f80250bb625c40f985f50096335400b85f9056e171417b801d1fe204d40408ccd0256163c2c484bf0b6205cc15682a109d63ac4277847d084e0fac64580e3036b2ddc5b9819b8ab62d3a0b9c1731f7a1284016813913661404215832907fe1f220b9c2331b1a11c44da412b8d861244095413580fe00942ed897103e617d40258cd5002e17e417b8ff1056e171409a858f0b1212fc0b982a1148a13ac27781c708fa0b641f58c83015a0cd20b9c58912e207cc7f8858f097e16c42e2801d03360b64158817908a61a8c74d8172833716244b881f30b8a099c1688d350a9e05cc81184a1067905ce1198d8d015a04c465b4135856e0bdc3618491026a33542be819b02e611f473981ad98ee3ef41e2419b90c21e54709880482e715d42ce84a909921132058c2430f2501fe01285f90316012c66a807f199a00942e28f1102e6013401285c500960bdc00e80b1200217d413b821d037a40b4254844c80ff00942fc807f031702ec439414389161ec205dc48b129501fe01285f50096335400b85f9056e18ac2e28f1105ee3fc405d847d05aa311403f821d043e366c61982ad09d6207c2778e3d084e050c6458079029f2aac09f8b32828704ac24587cf11f2289205dc0250bf2012c15b82f7054201fe2e28f110bea3114297813b05b611fc03f864d089e11c4280842b07ca0bea03fc6c30256122c0a180bb044e06f4016807e82873d2c4fc89bb140a162c417413b843a09da095c6c31eb21234470404b8642012a040d0230bcd01fe09c87c88097012c01285f5057e3944777404b8096394415f404b810201fc77b802502e63ec4027804b0bea17e415f80cb08e6) (q (ReplayFast.packedGroup 6 0xd6479940ef8bb614cc1a2810c81cb092c01e40d59b521772069c0a3073e0f0a068c0ff1a8d01ee1df8946807b05242398cb3056e01ec31385b1012a05242398d7f1c92116c1a58359007a15f406880d317b203bc49f825b00ae05ac21c832b111622dc62c873681a7025403d8473029235fc72485b108b60d6401e85d701a2025403d82b708e6052472485b108b60d643138355096612c425680851276008c52f812703f610e454583b901de24fc0ac888d0b2e0fe444740d1812a01ec23981491afe39242d8845b06b2176c01ec6270946347c086812702d6323c12d893f007a0ef407589ae807b12cc2588bd90a4a00f203dc09508e605242d8845b06b201ec25984b1095a032c119822b0106008c52f8ece819734ec14b40c181822f845f3855517d10306060855f0ab22faa060c55317c502ee5d6855d0ac6306205cc55b0aca305a03dc533012a0524239807b043e176c0868d7f1f4501ee2ed8533029211cc68f810d1afe01ea058c47302920d5436685b1096612c46bf845b09061a741ac808d1a6502be256823103fa1c1c300409582923d1a040c5db185e14c4125815a80d706ac595405b846e2d2a028c9a70d8500f65ec8ca7151500de7248d6e803b0f7c5604017825a07f2007c017003a060400b801d02be1b0c0078037007a17e402882b30572091c2fb8503092e01ac02d848d147d016e246805a80d7107c05581070216010c03b81b31dee09da02dc5cf1521014615982b908be17dc24b8839084a216a01ec03705660ae40078017003a17e401e85f700a222fc2e788ee80a3057c2e0403d900e203c0af86c30afe117c54d85f7102100de00b801d005617e40af81470d85003e00b801d02be1b0c0078491112900ae2fb85f901290076015894b005600dc00b8025003a00f4028806b000a0acc02d882f0b9e272202dc02b006e2812028c2b9056e0bac18e805a807b00ac01b801d001e02040288005056600f449e891b0b9e205a01ec00f00a200141598f89007a2674417403d90b22924236803c80a32984491883f0b4613dc09e846d0b761aa40288ca90566057408d8a12810300ac01b801d05720012035c0cb0057122c00ec8731142005c01b801d0056229476980b908ca168c27b85bb0d3e0bfc2ea402b804a00dc00e82b7056601ac00780170056020423685a309ee16ec7d6869f19ba36f4243886b04d221a2040c7ff08ca3eba035c8b310e2204424286c314f6236c238806b0d523f9c2be8e871bb210da035cca9090e354c75188e480572334404846d0b4613dc2dd869f19ba121c46282691b7a231a00ec037001e007415c802b1102232c45e88ed0b9e2032015c893002e009401b801d0572003c0158879110a20047198e35156a15f4243887d0a6602ac20e869b1e2100ae0128037003a0ae4007806b112a00ac2e78017048e1c3c388848711ca14cc340831d135101ae035802b08da173c43882ef007b10540c2401d806e005c007801d10f2221443b88750b4e0bc412b85e30caa1aec4008651007a0a642228080803b00744494081956a0b22035c017001e219446682f51a0e202401e88c308ca301a00ec037002e0094007801d05d60c2415f805b807a140412381990181007600e8895114a2244069885e806f17d4012c0250916280c24b8024805703d440840258cba228200bc017001e00dc01282b304910096012802b01a200de2fb80248057005c43940258056005c0128873006e0acc2458958804b00940ab802b002e003c14a805b057e050c245895f1c4a25a42fa897f1ace1aec66b86071bae046202dc0250056005c007879110f22204611868319ba17d46b38884804b00ac00b800f004a016c15c848b1035016e0078017005600940158037891617d4002402590020ae4012887510f2220443b84650bea22141788a9b180e15f42c1848710f61b0c678887c8057005c0a04025856e200200bc0170bf202ec01282b30572003c02d8081005601ac058846d006e2722035c48b0b9e1f4a015c5a3015e01ac01540af89161f7a040c2b305720204245883705e213dc164885308d2211c6df849510950206245883e80b7005c01280bb0bea0acc15c80af0102016c2458f85149102be42c878f015e20ea05dc025002e003c15982b90bea02ec07880f501aa11b401b80e5117903d6406880708ca1092078c8ed0f420396460806a81ab173c3cb40d38b4e095c1b140cb801e275205dc8cb0f32202445a8467098233ec79f402586420092058c5a300d5012e1218b4a804b0094025848b000902be2d2806a8103122c3fd40518d3e36e43b84025802e17e4028804b114200942d1879300d7119427b8d691e7d00963d0881101020092028c04b001e0adc18e80b100a1012e2fa80178642012c00b806b023e003c03580bb01960ae406989d7063a0354057846d139600de01b8d66815f02bc41c40d594963e1c42d40d38ffa1f543c685cf0fc1032e00b804b00d6025205dc497009501ae2fb801680970c840358017001e012a057c2f104862d32025c5f7063a0acc05888a50096228c5f684f70d862f7c29f870906fa1402035c017001e01aa040c2430f4101ae058806b056e0c742fb88a3016222545e8879301020bcc401885f09ee016c0a88bd7157a345c32540819166160427b8bdd1eee2f5a035c31d0bee01465e8804b803a) (ReplayFast.packedGroup 6 0x32445988ab115e36bc45640818cfa08bc03a4027804e2d945a28201169501fe1188ae100eb221c2458252804713d41fa8bfa804308d405c80ba803f0dcc1c1845a803b16bc0a485f5003a1994180830501e2007c37d86f70c721b9200fc0c90e5500762398f150b5e052400e801f06020c142f780210046255c68f84390bb60dc41b78b1a8047008400f85ef0b5e052400e8f53193600f42f985f51e6a021c046807519e2008c2398f15003a326c01e8021011a007c2f780871e6a01d4086836f0b5e05241b885f500fe2ddc5b98251033501fe2398f15003a326c01e8021011a007c2f780871e6a01d4086836f0b5e05247a98f1b0205008600f85ef060216bc00e86b908e6326c01e85bf012a3c54241851900420cbc79a808b074a01d425f829f0af5010653480c911c1008e1f8831680430524093829f022d007e2d7801d1fc605247a98c9b007a16fc04a901907e616bc00e81491ea616fc80c803d1a76153434a807e803b11cc64d803d0be616fc2fa80951a763c540a484fd003a0d5c4538021004617bc1ea83db090601fc0208115003d01062df84831a76049c4ab8f35011a31b47ce810d094e0104647407f8bea34ec027c5af029211cc2e4404187860cec077862700820324027807f0812230c21e888b05ca0eaa03fc0c910de223c7df83aa809f2e745fd84f5111501064c38b9d0b722782011c01d0292326c2398f15012a17d401e85f306ae008402085bf009e049c01183e91e6a0e8c241808d00ea04342b78c9b007a00740a484731e2a02542fa85f306ae0084020804f024e008c79a85bf0746120c04685dd00eb163c2c485db141e12fa027c01d0292326c2398f15012a17d401e85f306ae008402084fd1a76347c21c869d0bb60a5c7898413077201d412882330101010604a84731e2a0d5c45385bf007a326c1f083d707ba116476a808707ce347c7e4869d0b12176c13484bf03ea146a010c99f060a31d4626401d807a11cc78a814906b6013c00e83050329007e6368d1e803b16bc2398f15007a0d6c35981490b0e13f42fa8d3b003a1c1c2a68c530042142414b824b12cd00762398f15007a0d6c00885af12ee326c2df817d090614646ca801d074e290c2398f15007a0d6c00885bf0b5e25dc0be84830a32365400e83a70b1204341d985dc803b16fc24185af08e63c5401e835b0d66052427e8c9b0be617d404a839d0a161894811801d1276020200ecd3b052e00f404a814908e600747e2801f200208ac6cd85331866176c07780e91912116c304826b021a01bc1b78085131d007e15b8251003a007c01e8d3b052e0adc04a89a900820c14619860102a608c200fc03d003a3f140108d3b052e0adc239801f06ee010461984bf046202c405080fd12ae144c58d404188e600f41bb8fc5056e02542d585890af6347c2ee829f02d603bc0728d7d0aed007e15b8250803b34ec14b82b7007a0524239801f045608c400e8041185e34ec14b82b7007a0254239837701e212e40d180150a7e03f430487b30ce6152403a807e8083008415b81490cca01040a9831a808308d4020876509161bea020c0c90dee0c54387401d834616bc2f9866506ee1abc18d80f901fa03c400e80af1565007e00f801b00420adc04a814908e6010433280d10c023c541828eb90a6612e400d84ab074e0d3c07740d1812a052462a84ab0a7e176c077836f0219010615b80f108e600f41bb84b9034612ac69d8297012a16bc020816b01de1804794854900ff2acc03f80c90e0a150c387407f8ed2150c3b040418bb6347a010cd3b052e0adc01e8095029211cc2e285cd00420104800822b00fe04b4297852906ee3cdc30484bf034603c412d806f128501062e685c5007a069403980d318663f02010c5cd0b8a0adc01e8041034a08640f985dd04a2163c25f802119360c9c20c860080830524239812d1e6e052423985c501a204b422d80d508fe00f41bb85cd1a760a5c15b80951866320c2ee82310afa163c25f851b0a82014c027835701c63f8c359811b02320474064804110f504764b0804189ea29bc5638bcd17722c140208ba882370fb408f40e3812a171406880d519060524239812d08b60d5c02985cd007a30cc23f85dd0b1e12fc28d8d3b052e08c40bd837714be0adc08d811d019204ac00e898f0252038c46c80ab08161e72096c2ab054a0b52029c053030504ae15b84730d6614fc61741298792047e07180ab04a1038e29f80e2823b0adc0a48473023a0f2429f8c2f08b63f8c359805304a2007405580e2823b0adc29f814908e630bc300845b1fc61acc2a28053003a376c535411b8b9a00f406a8c331a760a5c11882b7023303f412840f5942e286c35b8a1881ab34ec14b82b7012a12ac7f883010636035407e80e50461035615b8ff106020352078c71d01921ba2072c6010a0603ba06ac53f0c01034e0d28e3681a30b6c14f886c807b00f423981491afd02be2ac855517562eec0ea8ac8807b0adc0578251007902be15b8d3b052e12cc258803d08e602540578d1f0d3a02c42ed80d506b2034406983c30046297c12585190461035676d8f150c0102c607c8d4a815f049c69d82970b62128c04a814908e6039407780b11db602ac22d80d509d210d46fd80ae8163025425180ef1a760a5c2d884b3096205242398345021a175c058845b0462)))) (q (q (ReplayFast.packedGroup 6 0x17c4219856684a70324182889308d2094a060c0050181094e6aa8c5b1a25094627a8248849b092c00289a118e1092e0028527139909261da800513b101ee002807a844b00141124247800a17fa11ec00513c508ee002831684730014300422b800a225a102c005060d07462a7802083772d9458b82051631003e002800f12f608ea013c027000a06ec76d82c2837700ac002800f047a176c2ec823903a206ec5c9822b128907460e88134847b035411cc0050471009e00286010bea009a11dc845001d009e11d8027001d08ee4bd800e84731844007403d9a7600f415d42379ce600aa007c12d00fe02ac06a800f04a108ce1c28500845307f40358cf283ff00140d741ef800a06ea0e4c32104a1062e1ae8c68830306040ae41738992066a0a3c32112f5050e0788ab8826715d41144127895e129c043812e82432f5437e8bda80a30454241404d8a1e04ca019c263140100c62c68bfb0ac22f52002c121046607bc09082330642003c08e8051001e020c0e48005009a00cc145901d02e6062c6498031024e17ea028c12104660c84007811d1d8a00cc0a3817b028607fc549805084670484190800f046302cc41e86cf16550486190800f15aa003c190821102421784075800e84232d945a5821115ad08be6f086730c2908ae13d8b18845305e40fe42278bda402a112c9e10916225a10ac305042908662f58403013108560a88214832312ec44f4031806240740c882188397072c0404223811a319201ec58f0b1200f403141d7988a022a0e3c1d7038d03b607685db027506ae2e281aa83bb175c2e841d783ae2edc0ea8ac483af078c0eb41c7974e2e240ee8aae828f00cc0a34199880610343cd4147828e003a05bc199016e058a0d1c50f0bc217640e3413f83320b340cc81a3016e04fa110c523115102be072845a805702bc3dd89bb0056224204dc4a50135027e06b809e843f087c44b411f823e09e20d3c31f0d6101ce0d28072826b395409a419b834e15d403140938126066a09dcbd90275075e0eb8ab68163010c058421f81920bb445241219696048456b421d825a0f1a10dc09505b908660cc848280e7137c0394105836e041203bc35d00ed085e1508634842b16bc158420f8806101c3f540c18be60c5a05dc4d30401008606080210ac202ea04dc4ad073a026a105c28b0502194a0ffc1ff0ea908060ff8c8480eb3f1403a411b823601d20fdc5e700e901b60368074801f003c03a41f983fe20720fbc1ff165103ae0ff80ea83eb07fc77f410d821a01d20b1c1ff02c507ce4bc807483e325c403a41ed83fe3c720e9c1ff0e4907460ff8eac839707fc3b541c983fe38c20e3c1ff03ed070e0ff8698837f07fc36341bb83fe1eba0dcc1ff0c2506de0ff9006836707fc6c941b18c8201d2077c0ef00e906ae0ff8ee0834707fc80f419b9bde01d20ccc1ff1c45065e0ff8e4e81d303a403a418b83fe3ce20c2c1ff1e0106060ff8f0882f707fc635417984b201d2034c06900e905de294807482e707fc60f4167844e01d20afc22300e9057610d807482b7088403a40ad815a01d20acc21d00e9055e10a807482ab086403a4153842e01d20a7c1f300e902960528074828f07fc0dd414383fe06da0a0c1ff049904fe0ff81f4816b07fc05a413b846601d209bc52f00e904d61148074826707fc29b40a1814201d2053c0a700e904c60f88074825f3c4403a412d8a6601d2076c0ed0ae201d2055c0ab00e904ae3248a0082530d7428041278b8a003c71d411f801e184c6358755087e014208ecb651656083c5a540738a2a018a01bc073006d046e0398a22818f01cc063411980e618a2086c0730a5503d60398fea81e301cc6ce40ef80e61652074c0731b35039603986a281c701cc288409b80e6370204ac0731905021e0398d6e80d701cc690406980e630ca031c073097d0136190827f02be013436185f9091e220a026c50304fe2ad42808b51001e08dc03a4005809a21cc24582b9000a018c0af859b0d86003c76d853b10821404026807500d226f44a88d0f12a501a6280858318120e546024005857201342fc8087110217d4002406392960136190800f00c61404037804d01ca3cc420e810a809b003c02682b900c6186c03a8bd901063ea40fc4063809a0ae400781b90572003c03a806900c608e403783a100d62aac0d58889170d01ae5cf823b17ad01a602682b9001e01d475d806904b61b1c080406980de01ac555406380e6013415c80d3056e003c6528083012a018c0348d291906026c1698622812b003c12d86c702120eec39281d0809b003c03a8095056e013204ac00f00ea0ae404a8e5501aa038c072cc891e6214041a883bd07762e5a071c2b9001e025403a861f11123af2026cef10099026e039816b0631001613980048133249c0648868812f025c04d800f01920262069c0d301921bb2069c0d30e5503561158a8b00e9034e19081a50342003c03a8e55151612ac25c80d50a7a0ef439184bd1d1a034a06ac321001e01d40d281a1151614e40d2800f00ea068472a8a8b077a1c8c2ed80d392e637cc086813681a31cec03a40b989463a4a058c073034a38ba057c30f1121025675381b700660202026c1c911e20bf402688e315160eec08440878f76021a045cc9f1f3a15e42ee4087937617e423b85f31db6127c281841901ea) (q (ReplayFast.packedGroup 6 0x7fe06b86e28393035c0e4410b821607fa081c10303fd041e08381fe821304240ff416382c607fa032c06503fd086611281fe815702ac0ff4211883e07fa107c41303fd081e20c81fe81ef03dc0ff40fd81fa07fa07fc0ff03fd03e607c81fe8187030c0ff40c5818a07fa05ec0bd03fd028605081fe814f029c0ff40bf817e07fa079c0f303fd08060d2822883f709cc13d404f856a013a0fcc23115a907762b981dc813712e404d4127810a049a0fbc085043902ee04280ba836302140d841ef810a08020f6c12d078507862668fa681a3021406841cb810a2b4a097c085025d01d60428074838702140fc412d810a04b20ddc35d085106e61ae834083670d741a341ab86ba0d0a0cbc39704910616207824882ef0df4124416d86fe09220b2c3310491058e20e8248826f0dbc124411d8666092207dc379049103be1c6824881d70e2c12440e986f60922065c389049102d61c1824880cb019412440b388e20922051c3530491021e1a8824880f305b412c406f8492140c0ff406b849210840ff40698be60752033c085025a070a020c41b049100f6042808700d21772018c03116c9007e2d6845a802b005400f80cb1bc1007e00a802f003e36642ed808500de07ec03781c8803f005401e81691a761bcc30c8015005e00f469d834300de0e0c03386f31d9a007c03d804105063ee46ef403d802a0214069803d02ee04dc3738adb1a3e0dfc0b2853f00d608e201ec015007a01e40378e6318c601fa03cc079002900f600a803d00f3250c6d1403d802a05ac042802f0032005468f8349094e00ac13a827104de0a7c2e280ee802b096400a80b3005e021405183451b4601d42e2802f068a129412e807903fa00f2051c253005e02cc00a838306e602d41a485910bba16fc06082930146266c6c040c1854a0a8a05ac38306fe005479385bf093e08e200ac0b31d9a00bc3738adb06fe0dcc05a82530c8a11c40c1801500f6028c28189d30182377a00ac08517e601c400a80e8816b2b6c1b9802f0dce176c069808504f203a4645878501c902ce6f0802f09b200fc0de40a38a0608e2042c1470166084404280830006028c0fb40858006028c05a85bf010902d6059814701aa000c05185d304721b640f6828102f607bc0dc8f2f1faa2f4c0dd842f097613145e74085810a07da059c0eb03c102a60c28134814702d405980b5040e028c0a38ec50239028e07d8147016a081c054811d01460a340d540fb816a02ca054c207028e02a405a80a301f6058c0d540fb840e02d40a380d5039606cc2ee80fb1cf9058e0cb811c816b081c05a80a302c6078605a82070d9e003a05ac207000600a40f080b4840f051c108814701d62b52101c3f5020906660d081a5001d06160c28002808307fc10784070192066402040fb81f6000a0eac297114501ae035801e836f0a3c11c41a388f209220c3c1d516e903060608218827f2d2c55181e516c5041644e80c9044d02de0c380c904c10136075804c8007051c05b8003020904e613280c911d104160f78b4a816f084456a8139020a068c09c80b7053a091c287813e816f107c5698ecb0bb202da09cc1ff042204e40db8ad4835706ac2ee41c38b7e177201fc28d007d04fe09f81c283c704ec267829a81bb041c06e81fe8203040409c81fe83ab2f542ab8bfe800701ec0018b4b03aa1b3c0e9881f04ed07560018b4b16ca075455180fb0ac62d820eac003169601ec0ef81e503b22cac5b1896f1671000e07c8aa300f6078c5b280fd16c2157c2aa8b6316ce1b541018f23165602cc5a281d50986141459c8f051e061bbc14a8b59058e38f400141e38d9e2cac0f181d516c6207c59c41e18bb202120e9cb2b03c22d8a0a5cb6116be0d7c5b1412b829604aa0a0c1d3028205ec57580fd01f20e4c124820705560d845b742ab83a6050457580fd16e5081e0e9814115d603e455341d382b62baa05bc503049213d40e98c2b016e081a14ec0eb02690a6e09d8f79026909ae1a7824884d311d4124420f841e09ac206826884c7202c064826285330fbc12a403d81aa03e403f4005800a00f210cc00504310a5e002844084430014110404f800a013a04cc0050131083e002820e80830014020421f800a087a130c00504c10a460028448833f00140cf4193800a064a147c0050e290a2e00282ce851300142f24283800a30ba13fc0051a9509f6002830c84f7001415d4279800a0af2135c00514d109a600287e684cf00144674265800a29aa131c0051085097e00288d284b7001446a4259800a0b0a12bc0050615095600289da84a700141604251800a3e9c00581bd0502097c5fb82c0849b096c03d423d84ca0b52113c00513b908960378248835f0e4c124401d800a007430041958ce60922011c0050bfa19cc0114151800a17f2060c0050f71008e0028023112e125c060823d0047032411282270046094444940238796093411380c9044a09240118447091e1e5c45d8d2d092622e2011c023000a092422381ae80470c140a8824d019208941248ef507ee3a540ca846f093a008c24788e684a30c140a88477032a0fda126c0c90182228a113c249044e18c433042279a260932112c0050c0603062f980c1044906561138194818300142f98317090a112c124824d04a2030412984090b7e196c66386850d0e168454683650d26) (ReplayFast.packedGroup 6 0x11a41a6836d081204e2009c3390275001600080850156042c04180d30002097409682291ba613541ce823518ee08ac013800f08d6001412c400f80f615f47f386ab0cce14640cd8c5f08f90006000800f00260ce42508086800301ec0008085001e15f4009815d1fce04b47ae809d07360024003833902ae0fb4028808b02c5004e0968013013e072409d409f800202140a980288027027c0078001002604b4042821102c602ac0c583c50a3211f4041822104720c040fd409f802608da045c6a90d120166234849b047501460678100803b068c23981b2801f020c068824b00ce00dc10880410822003c12283151149005e041822a801f020c12d818d04cd0006096800f0002374c04e812f0b86019c00b801d010a06f48168c770a5a02ac0ad807b00b210440284059810613ec5eb823f04be12143e54001803a003c1f6812d010a0ea42508fbd067231dc0f883c50736021c0dd808300f613e411a857d035204a445b81410d4e000413d863d0d26183414a81eb03ce15ac302805909ba0712043c49d010309fc12c4017802e162408f800e802f005c2378036802f003c174812d01b6005a00ec041003a00da028c12d001e027404281bd205a31dc251852d0a92027a00ec163025a021400b80ad0392020200bcf5d001d004e00e8185011615d4009812d010a021c2288239016603a42ce8287004e05e402883c508fe005c05c82cb1be10146045801d010e02cc1438051004d021e04585d7003a004c04280a3025a021c09d801d0392058a043c01d011604b40608087078a059414340878116135c00e85750026034c1d6839d073e018c0438239050e007c74d843901ca08b2060c08b0bae0074009808501470ec424180ad014a034c08a8ed902360a0c051401d811604b400e847f022a31b416881ad004d0076045801d0b8a170c2df81dc803b00741d68482803b0374045801307da030421c822d003a0382060c0830442022c2ba8013010a39d42358287004e05e4060828303f50376045857500260fb406e859d08e603862be84f50b6e1aa434480831006308411d40df810615046f5889c81bb022c00985d708a215d404284a3094a135c0138179018204541688c6c818334d411c80170a9a0b2c147408b802600de03382388027020c09680d300821044045812701a204bc0eb82711faa127427a800b0442004c0d881b3045e132c04d401384e2044c009826d03ae00dc25183fd018100de0418221010a034c01e80370b62116c274809b013f056c226409b963e3012045c5f3025a037404f808b18da34f408a83ad01360774241409f81060374237857d082208442f980df1a7a08b466a8535004e0b2c2a780b7013e087c2838b0281bf010427a84110be60fb4096832b07720eb466c8bc30d22020411a80b70ad503762ba80dd09aa167206ec287010a009c06e839d0b86053c0bf40dd8106009c2ba8411008217cc096808508d605cc2a480511b8e13d409982cb016e312410f8c1080a30ec45e185d700a231b206dce9b1cfe01fa041c083005103360a9815b001d020e0e48082819308a40a840b18b960542041c0830162033406480830a7e237c2468254819b020c0ca8b6107ea04141cd8229092e0752065c08900f502c60648211092a0952057c3f9020902260e480188107122c11d407d810e065a03bc12d0049016e1db820c808f177c5a5402d970a138c26f859e805301ec00ccb4b0032011c0ec8b38803300b401480d51546006416b8f9f00a7061c35a8b550ac62dfa014c0190252016c01681f900522a8c00c8243098e014c27f402980b62a8c0148019098e00b40fc8f9f169e01dc07784ff09c23924029836b02d201c2029c21900ca03bc2598e4900a6094a03bc05b005a07e4205840101560a6202dcb4b04860064551802d026a40bc1408171025203bc07d82190552094a016c02d1546011c59c81d9169500b6016804704ed010e0418ee4805b0064817802d0302133402d80af00ee03ec07580dd008602c4044820b04a6094410c812508fe033477183e280ef00b403e8169008a01da057c16f04a501f62668e491709016e00c8f9f003240bc15a828103c200b4811887f0302069406e80430162022403b814d022e03bc07d89a3015e1d32029c0290292039403880a0808f00642728a111e0a3bcc0e68047070e014a023c0e1021100665a581d30222037c00c86cf09a6011c0fc81bf03ea0402023c15902e20a9c03e401980b6037c088813f0032057436b8170803304fc06f8b4b01023bc477984a3008e00b40d082ad0196006406d809504a1036e65681fc81972b5c023802d01622bdc06d8747020e05bc03b80ca81bf037c5a5411185022d2c10b80df9672076c5b1407d9dee2bdc77d81f916960984551810101be07940ef80a7021201f45a38111164d01f603e8b6316ce2cac0ce84e5024613347d390230c862e14335832284c318845b18efb1d1505c616382d50495044627284cd1f4e04441298b8502e102be2d780ae8147039405142138736084a12ec085015607da035c06b0a7d0926017803913cd091e1088d908463084430c4229810a02ac0f6412b818a04aa113c4d50365028e051845a82e3068c10c8170844b02cc0b28438842709ac1f240d781ae084a10ec0d7070106ee06b81ba80e3035c03840cd81ae0332067c0d7019d))) (q (ReplayFast.packedGroup 6 0x15a434b867506d2118c11d400380060e6c00f800d00f63ba43a7400d804e040c2cf844f08ae01ec4aa874e801700a4013839b0782271c268800f0452008c118810302a2127c3fc8edd017e151c2f48013034e07bc241800d001604340be823d04b1003e0178013093d000e001800e802300a400880f3032a084c5b080af047500460ca8239003a00840138033023a01dc3ec8017004e003c03f8ded00f608d411480051ba6006c1cf839d1c2e15f41008011109100ce0fb80248043065400e807b004e00cc01081af001e040c76f874e804302e448b84df00e61b1401083c680670e6c019401d828e009c01a801d004e00dc0e186c5017614241098135017e082201bc027078e05ec09d4035810a07542908b65098e013405440278156051c0144021801e01fa00fc35701860f9200dc085045204b4007851900fd00562d78150802318b4018400999aa092a000c009000205b40bb800f0e9e01ea004c001026e03a4003c1831f2d000600f8009002a001c000820d035612940fe80250b8a01d2000c007002a0002003c4f5002a0fb41958007006e15f466c868500b1001e017800709ea004400a83ed001e008403d8129004e026c012802b047216fc793801a804f00d409d8235065615f426a803b0372009c0ea8489012d009e218802f0b260202010c0151dda00bc01a801f0022003c26881550a1e06e4010810107b2093c2ed843b08a206da00fc46900120fb4007832b003e00d403f81350a3a08d427a856d0d2e1a4433a867f1b15007e00f80d500fe03f41dc8ee4803706e425181cd1d5d002600a800f0012007c00d80a100fe023c04680251d0608e200dc009002a0874000c025047200040334011802200540c580368023009c00d80110072007c00a800f041a3644251821d1dda02841d180bf027601fc07f8131044601ec0e680250b7e12a404383eb038e115c0958256804f062c01c801f004e311400a8024804f003c01c801f002a009c10e83b900fe06940fe85510a2e06ec69a810f12ae28040638f54804f00e400f800f004e0ee407e820d1dd60352013c039003e062c00a800f00fe06940fe84a5095a12d401e8024803f134402d4015801e007c020806d002a010c01f813b01aa081c0538247004d010e007804100da134410681b9006a00e423780ed1fa9000626a8227041a164c0004041803e17cc0e4820700f6153c05b84f90252300a01fc13b01aa00d4021403b89ea37441e84027849a36142264021841a00d414d401f802e075400f821109260a6200fc3ed03aa00841958027005e1bcc106846f09a213545b2843b0a3e05ac00f8262804f075401080d70722009c5b2851f0522098c01d8189013100ee0a282491c0e06ac7728d83018e0362013c39109a208340038009006a00e406c8e6113ce0152010c00f039201b200fc05d06cd003e0078c76803b06d409085650aba300a007c00f007e3782007c03b09b2003c0098020801f003c055801f0052057c0ab8027008201ec27b801d05162e445b140418076068402080e5073e011404880f70065011601d84d9090237b40b181b31e4e0092020c20501062d72013c02902ae003c055803b0342009c0788175017a3d02013c00f005202ac0af8025051a268c097818f01ee1a6a007c1c9001d00761408170801f009c023800f03fe02d401d807106d6059442980570352168403d8019046a13dc00e400f801e009e0ad8028803b07ac2da85ba801f003c013807b02da0074020801902be1a6c2ee802480831b64007402789b200ec0d98d3b004a007626c803b003a00860248194801f136401d801d008a08c403d82430042003c025804100fa065c22a807b09ee0684013810d00c60e741e1815b17ad012e26c803b003a0122010c04500f608c426c803b003a0684025816702b60ee402f802109b206841e780e300a50086240807d032e00842de826b13bd012e02284d9007600740258049809206ca025c23100821a6c0af80e6808b0a3401bc0370049009e81182e0803f007c0e4801f009601ea00fc0270076136403d801f02c602540d980451546018402a4049a0463e9c21d4045851a342a00fc0ab003e040a019c2290049009e03d802701ee0062013c01f0156009c6f6815f0215009e00f80ab0116009c14082dc804f055c085401f80f6007c0798018803f022c04980ab012a02741d98233007613640d0801f004e309c0988021140217bc40c402784363d04019401f876600ec26c81a100ca011402481b30a963c9c08c8027003d02760558ded02be041a04ac0ff0051024e03d809301fe0062049c09d0466068401d808b012a0ecc04981d0813b11fc0644095841e34d41cd8ab10129024e05581a101e6055c13e8f410285022e2e280b08107020c0cf40878106064a03cc08311250156041880280a3020c45240318106217a013c025002709a423781b2801f04a40ca4001825a0004009803100260014000812d001e07b46bd839d1ba6009c235854d1635009e0fb816509ea102c5fd4013800a04b404281c9025207cc00980a518ba024c02a8c87044a138c27080788027000409681f718ee04ea007c08501990016002823904620962002c0830002097409682291ba613542be832b073a02140558d7b0be6001402b8013046a01ec63b822b09ee3f9c013800f0d4e11ac62b81650e6e) (q (ReplayFast.packedGroup 4 0x127a000c001003e0752000c01d03aa000c2c0857f004a00ac0008190800701ec009832d0afa000c0068d75025201ac0124003800e01ec001800b0e9d000638480010a7d002e14684a118ee166c69e8024800f003c00582a7000d003e0058151001e0ad4150804f0b35003e0058007839e0a24003400b83aa0094005846f0035002e001807b04b20a343a78253002a0ab429840038afa002c03d8003001b01ec1218020801705bc12c8253050a015c2be81d500f613dc2db86a70d5218f4654802508de09a40088151093a349427b800d001e090423681e903820854005813d02c1000e36c8019000603fc24f8024803303e400c402183aa01ec00284f70b6e147c2038d58803f403400240038006078a00ec0030395006e00185988027000c7bf401180063d5a007c00304c5003600182548017000c48440058532000e03d808900060844107816307da002c0428005033204b40558001078a06c41ce857d01ea08e42d6800d046a01ec00b8fe70d3e1aac33b866701be317c147400d851a04ea005c00304220092001c0110006002c03d84f904062fea005c1290021000e0018011004e002c1e384cb0059002e0018011098e00b2001c00302960042001c0271af60044014800300f613e41cd80f31e260f941a5854100ae0cac00582350a3a) (ReplayFast.packedGroup 2 0xc0288001001e00c2001c0070019000600680010be60144065800d000601bc005800900f20014082400b80160fea006c00d047500160028443002d003e6678016801b121c002400b85ce005a003c0690ba60002001c0c5000611fc10388d7093d000e10380c5141a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22297 : (runProg 6 (evenMask 217) (s22297,get4 s22297 0) p22297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h46 h56 h60 h64 h78 h80 h84 h87 h94 h110 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u49 := Z2488
  have u113 := Z2489
  have u105 := (R (R (R (R Z6258 u16 16) u30 30) u80 80) u94 94)
  have u111 := (R (R (R (R Z6260 u16 16) u30 30) u80 80) u94 94)
  have u92 := (R (R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80) u94 94)
  have good : Claims4 f s22297 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4905 u78 78) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1096,(R (R Z5576 u23 23) u87 87),Z1096,Z1096⟩,⟨(R u56 Z2061 56),(R (R Z7787 u30 30) u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨(R u65 Z225 65),(R (R Z5083 u78 78) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 Z1335 92),Z5806,(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u109 Z2327 109),Z3722⟩,⟨⟨(R Z400 u80 80),(R (R Z5222 u23 23) u87 87),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1611,(R (R Z7139 u30 30) u94 94),Z1611,Z1611⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z4158 u78 78)⟩,⟨⟨Z724,(R Z5417 u84 84),Z724,Z724⟩,⟨Z1877,(R (R Z7393 u16 16) u80 80),Z1877,Z1877⟩,(R u60 Z2959 60),Z4706⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4965,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1133,Z5625,Z1133,Z1133⟩,Z2093,Z3439⟩,⟨⟨Z276,(R (R (R Z5110 u23 23) u78 78) u87 87),Z276,Z276⟩,⟨(R u92 Z1388 92),(R (R Z6767 u16 16) u80 80),(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u49 Z2495 49),Z3859⟩,⟨⟨Z478,Z5261,Z478,Z478⟩,⟨(R u128 (R u92 Z1669 92) 128),(R (R Z7261 u30 30) u94 94),(R u128 (R u92 Z1669 92) 128),(R u128 (R u92 Z1669 92) 128)⟩,(R u56 Z2749 56),Z4364⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5463,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1930 109),(R (R Z7457 u30 30) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2999,(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5010,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u56 Z1219 56),Z5691,(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u43 Z2212 43),Z3517⟩,⟨⟨Z331,(R Z5137 u78 78),Z331,Z331⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R Z6850 u30 30) u94 94),(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,(R u49 Z2528 49),Z3886⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5327 u23 23) u84 84) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1778,(R (R Z7318 u16 16) u80 80),Z1778,Z1778⟩,Z2787,(R (R Z4420 u23 23) u87 87)⟩,⟨⟨Z936,(R (R Z5521 u23 23) u87 87),Z936,Z936⟩,⟨(R Z1991 u110 110),(R (R Z7597 u30 30) u94 94),(R Z1991 u110 110),(R Z1991 u110 110)⟩,(R u109 Z3137 109),(R (R Z4816 u23 23) u87 87)⟩⟩,⟨⟨⟨Z161,(R Z5060 u78 78),Z161,Z161⟩,⟨Z1284,Z5746,Z1284,Z1284⟩,(R u43 Z2246 43),Z3616⟩,⟨⟨Z360,(R Z5167 u78 78),Z360,Z360⟩,⟨Z1572,(R (R Z6962 u30 30) u94 94),Z1572,Z1572⟩,(R u113 Z2603 113),Z4116⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5373 u84 84),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1850,(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),Z1850,Z1850⟩,(R u56 Z2853 56),Z4562⟩,⟨⟨Z1002,(R (R Z5546 u23 23) u87 87),Z1002,Z1002⟩,⟨Z2041,Z7673,Z2041,Z2041⟩,(R (R (R Z3232 u47 47) u61 61) u64 64),Z4857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4910 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1102,Z5592,Z1102,Z1102⟩,⟨(R u56 Z2066 56),(R (R Z7792 u30 30) u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z3337⟩,⟨⟨(R u65 Z232 65),(R Z5091 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1343,Z5822,Z1343,Z1343⟩,(R u46 (R u45 Z2332 45) 46),Z3762⟩,⟨⟨(R Z404 u80 80),(R (R Z5227 u23 23) u87 87),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1620 u87 87),(R (R Z7173 u16 16) u80 80),(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R u113 Z2708 113),(R Z4168 u78 78)⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R Z5422 u23 23) u87 87),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1881,Z7403,Z1881,Z1881⟩,Z2978,(R (R Z4737 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4969 u23 23) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1142 u94 94),Z5631,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R Z2100 u120 120),Z3462⟩,⟨⟨Z286,(R Z5117 u78 78),Z286,Z286⟩,⟨(R u92 Z1392 92),Z6779,(R u92 Z1392 92),(R u92 Z1392 92)⟩,(R u113 Z2509 113),Z3863⟩,⟨⟨Z495,Z5270,Z495,Z495⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7295 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2769,(R (R Z4380 u23 23) u87 87)⟩,⟨⟨Z883,Z5498,Z883,Z883⟩,⟨Z1943,Z7474,Z1943,Z1943⟩,(R u107 Z3037 107),Z4779⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5027,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1248 u84 84) u87 87),Z5701,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,(R u43 Z2223 43),Z3557⟩,⟨⟨Z344,(R Z5142 u78 78),Z344,Z344⟩,⟨(R (R (R Z1489 u13 13) u30 30) u61 61),Z6874,(R (R (R Z1489 u13 13) u30 30) u61 61),(R (R (R Z1489 u13 13) u30 30) u61 61)⟩,(R u113 Z2550 113),Z4010⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5331 u23 23) u84 84) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1782,(R (R Z7328 u16 16) u80 80),Z1782,Z1782⟩,(R Z2834 u120 120),Z4492⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z5527 u23 23) u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1996,(R (R Z7602 u30 30) u94 94),Z1996,Z1996⟩,(R u109 Z3145 109),(R (R Z4821 u23 23) u87 87)⟩⟩,⟨⟨⟨Z178,(R Z5065 u78 78),Z178,Z178⟩,⟨Z1293,Z5763,Z1293,Z1293⟩,(R u60 (R u43 Z2250 43) 60),Z3620⟩,⟨⟨Z369,(R Z5173 u78 78),Z369,Z369⟩,⟨Z1578,(R (R Z7003 u30 30) u94 94),Z1578,Z1578⟩,(R u113 Z2613 113),(R (R Z4126 u78 78) u84 84)⟩,⟨⟨(R u92 Z599 92),(R Z5385 u84 84),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1861,(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),Z1861,Z1861⟩,(R (R u56 Z2862 56) u64 64),Z4586⟩,⟨⟨(R Z1014 u28 28),(R (R Z5554 u23 23) u87 87),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R Z2047 u111 111),Z7679,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u128 Z3239 128),Z4861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4920 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1111,Z5602,Z1111,Z1111⟩,⟨Z2077,Z7809,Z2077,Z2077⟩,Z3395⟩,⟨⟨Z244,(R (R (R Z5102 u23 23) u78 78) u87 87),Z244,Z244⟩,⟨Z1353,Z5837,Z1353,Z1353⟩,(R u46 (R u45 Z2336 45) 46),Z3828⟩,⟨⟨(R u65 Z440 65),(R (R Z5234 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z7185 u16 16) u80 80),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,(R u113 Z2718 113),(R Z4188 u78 78)⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z5426 u23 23) u87 87),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1885,(R (R Z7414 u30 30) u94 94),Z1885,Z1885⟩,Z2990,(R (R Z4752 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4977 u23 23) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1146 u94 94),Z5642,(R Z1146 u94 94),(R Z1146 u94 94)⟩,Z2195,Z3467⟩,⟨⟨(R Z295 u78 78),(R Z5121 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1412,Z6788,Z1412,Z1412⟩,(R u113 Z2513 113),Z3874⟩,⟨⟨(R Z506 u78 78),Z5287,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1768,(R (R Z7301 u16 16) u80 80),Z1768,Z1768⟩,Z2779,(R (R Z4392 u23 23) u87 87)⟩,⟨⟨Z908,(R (R Z5511 u23 23) u87 87),Z908,Z908⟩,⟨Z1973,(R (R Z7503 u30 30) u94 94),Z1973,Z1973⟩,(R u107 Z3045 107),(R Z4794 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5040,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),Z5710,(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,(R u107 Z2229 107),Z3575⟩,⟨⟨(R Z350 u87 87),(R Z5151 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1509,(R (R Z6908 u30 30) u94 94),Z1509,Z1509⟩,(R u113 Z2554 113),Z4046⟩,⟨⟨(R u107 Z557 107),(R Z5343 u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u107 Z1818 107),(R (R Z7338 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R Z2838 u87 87) u120 120),Z4520⟩,⟨⟨(R Z988 u87 87),(R (R Z5534 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z2021 u47 47),(R (R Z7652 u30 30) u94 94),(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z3153,Z4836⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5072 u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1305,Z5789,Z1305,Z1305⟩,(R u107 Z2270 107),Z3654⟩,⟨⟨Z383,(R (R (R Z5194 u23 23) u84 84) u87 87),Z383,Z383⟩,⟨Z1585,Z7023,Z1585,Z1585⟩,Z2626,(R Z4140 u78 78)⟩,⟨⟨(R Z613 u80 80),(R Z5395 u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1866,(R (R Z7381 u16 16) u80 80),Z1866,Z1866⟩,(R u113 Z2921 113),Z4616⟩,⟨⟨Z1076,(R (R Z5560 u23 23) u87 87),Z1076,Z1076⟩,⟨Z2051,(R (R Z7771 u30 30) u94 94),Z2051,Z2051⟩,(R Z3263 u111 111),Z4878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4938 u23 23) u84 84) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1125,Z5610,Z1125,Z1125⟩,⟨Z2084,Z7843,Z2084,Z2084⟩,Z3433⟩,⟨⟨Z263,(R (R (R Z5106 u23 23) u78 78) u87 87),Z263,Z263⟩,⟨(R Z1383 u28 28),(R (R Z6722 u30 30) u94 94),(R Z1383 u28 28),(R Z1383 u28 28)⟩,Z2435,Z3847⟩,⟨⟨Z459,Z5249,Z459,Z459⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z7229 u30 30) u94 94),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u113 Z2726 113),Z4236⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5455,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1889,(R (R Z7435 u30 30) u94 94),Z1889,Z1889⟩,(R Z2994 u124 124),(R Z4757 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5000,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1215,Z5658,Z1215,Z1215⟩,(R (R Z2203 u105 105) u110 110),Z3500⟩,⟨⟨Z300,(R Z5130 u78 78),Z300,Z300⟩,⟨(R u92 Z1451 92),Z6801,(R u92 Z1451 92),(R u92 Z1451 92)⟩,(R u113 Z2517 113),Z3882⟩,⟨⟨(R Z511 u78 78),Z5298,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1772,(R (R (R (R Z7311 u16 16) u30 30) u80 80) u94 94),Z1772,Z1772⟩,(R Z2783 u120 120),(R (R Z4404 u23 23) u87 87)⟩,⟨⟨(R Z931 u84 84),(R (R Z5515 u23 23) u87 87),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1982,Z7552,Z1982,Z1982⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64),Z4812⟩⟩,⟨⟨⟨Z151,Z5050,Z151,Z151⟩,⟨Z1275,Z5730,Z1275,Z1275⟩,(R u107 Z2240 107),Z3591⟩,⟨⟨Z354,(R Z5158 u78 78),Z354,Z354⟩,⟨(R Z1515 u94 94),(R (R Z6926 u16 16) u80 80),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u113 Z2558 113),Z4080⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5358 u84 84),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u107 Z1830 107),(R (R (R (R Z7344 u16 16) u30 30) u80 80) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u56 Z2846 56),Z4536⟩,⟨⟨Z995,(R (R Z5542 u23 23) u87 87),Z995,Z995⟩,⟨Z2032,(R (R Z7656 u30 30) u94 94),Z2032,Z2032⟩,(R u128 Z3186 128),Z4850⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z5077 u78 78) u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1317,Z5797,Z1317,Z1317⟩,(R u107 Z2277 107),Z3683⟩,⟨⟨Z391,(R Z5207 u84 84),Z391,Z391⟩,⟨Z1601,(R (R Z7063 u16 16) u80 80),Z1601,Z1601⟩,(R u56 Z2647 56),(R Z4148 u78 78)⟩,⟨⟨(R u109 Z663 109),(R Z5402 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1873,(R (R Z7388 u16 16) u80 80),Z1873,Z1873⟩,(R u113 Z2937 113),Z4648⟩,⟨⟨(R Z1091 u87 87),(R (R Z5567 u23 23) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u56 Z2057 56),(R (R Z7777 u30 30) u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u128 Z3306 128),Z4892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1098,(R (R Z5579 u23 23) u87 87),Z1098,Z1098⟩,⟨(R u56 Z2063 56),(R (R Z7788 u30 30) u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨(R u65 Z226 65),(R (R Z5086 u78 78) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1336 92),Z5816,(R u92 Z1336 92),(R u92 Z1336 92)⟩,(R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111),Z3758⟩,⟨⟨(R Z401 u80 80),(R (R Z5223 u23 23) u87 87),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1614,Z7149,Z1614,Z1614⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z4160 u78 78)⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R (R Z5419 u23 23) u87 87),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨Z1878,(R (R Z7395 u16 16) u80 80),Z1878,Z1878⟩,(R u60 Z2962 60),Z4708⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4966 u23 23) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1134,Z5626,Z1134,Z1134⟩,(R Z2096 u120 120),Z3451⟩,⟨⟨Z277,(R (R (R Z5113 u23 23) u78 78) u87 87),Z277,Z277⟩,⟨(R u92 Z1389 92),(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94),(R u92 Z1389 92),(R u92 Z1389 92)⟩,(R u113 Z2506 113),Z3860⟩,⟨⟨Z484,Z5263,Z484,Z484⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7263 u30 30) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u56 Z2750 56),(R (R Z4370 u23 23) u87 87)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5476,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1931 109),(R (R Z7458 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u60 (R u43 Z3005 43) 60),(R (R Z4770 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5013,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u56 Z1220 56),Z5693,(R u56 Z1220 56),(R u56 Z1220 56)⟩,(R u43 Z2213 43),Z3521⟩,⟨⟨Z333,(R Z5139 u78 78),Z333,Z333⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R Z6851 u30 30) u94 94),(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,(R u49 Z2529 49),(R Z3980 u78 78)⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5328 u23 23) u84 84) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1779,(R (R Z7320 u16 16) u80 80),Z1779,Z1779⟩,(R u56 Z2795 56),Z4450⟩,⟨⟨(R Z959 u23 23),(R (R Z5522 u23 23) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1993 u110 110),(R (R Z7599 u30 30) u94 94),(R Z1993 u110 110),(R Z1993 u110 110)⟩,(R u109 Z3139 109),(R (R Z4817 u23 23) u87 87)⟩⟩,⟨⟨⟨Z172,(R Z5061 u78 78),Z172,Z172⟩,⟨Z1286,Z5753,Z1286,Z1286⟩,(R u43 Z2247 43),Z3617⟩,⟨⟨Z363,(R Z5170 u78 78),Z363,Z363⟩,⟨Z1573,(R (R Z6973 u30 30) u94 94),Z1573,Z1573⟩,(R u113 Z2604 113),Z4120⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5374 u84 84),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1853,(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),Z1853,Z1853⟩,(R u56 Z2856 56),Z4568⟩,⟨⟨Z1005,(R (R Z5549 u23 23) u87 87),Z1005,Z1005⟩,⟨(R Z2043 u111 111),Z7674,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64),Z4858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4913 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,Z5593,Z1105,Z1105⟩,⟨(R u56 Z2068 56),Z7803,(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3339⟩,⟨⟨(R u65 Z233 65),(R Z5093 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 Z1347 92),Z5823,(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u46 (R u45 Z2333 45) 46),Z3763⟩,⟨⟨(R Z405 u80 80),(R (R Z5229 u23 23) u87 87),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1622 u87 87),(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94),(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u113 Z2712 113),(R Z4172 u78 78)⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R (R Z5423 u23 23) u87 87),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1882,Z7405,Z1882,Z1882⟩,Z2979,Z4743⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4970 u23 23) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1143 u94 94),Z5632,(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R Z2101 u120 120),Z3463⟩,⟨⟨Z289,(R Z5118 u78 78),Z289,Z289⟩,⟨(R u92 Z1393 92),Z6781,(R u92 Z1393 92),(R u92 Z1393 92)⟩,(R u113 Z2510 113),Z3864⟩,⟨⟨Z500,Z5272,Z500,Z500⟩,⟨Z1731,(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),Z1731,Z1731⟩,Z2770,(R (R Z4382 u23 23) u87 87)⟩,⟨⟨Z894,Z5502,Z894,Z894⟩,⟨Z1962,Z7479,Z1962,Z1962⟩,(R u107 Z3041 107),Z4782⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5031,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),Z5707,(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,(R u43 Z2224 43),Z3564⟩,⟨⟨(R Z347 u87 87),(R Z5143 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1503,Z6875,Z1503,Z1503⟩,(R u113 Z2551 113),Z4012⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5335 u23 23) u84 84) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1784,(R (R (R (R Z7334 u16 16) u30 30) u80 80) u94 94),Z1784,Z1784⟩,(R (R Z2835 u87 87) u120 120),Z4494⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z5530 u23 23) u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R (R Z2017 u37 37) u47 47),(R (R Z7603 u30 30) u94 94),(R (R Z2017 u37 37) u47 47),(R (R Z2017 u37 37) u47 47)⟩,(R u109 Z3147 109),(R (R Z4824 u23 23) u87 87)⟩⟩,⟨⟨⟨Z180,(R Z5066 u78 78),Z180,Z180⟩,⟨Z1296,Z5769,Z1296,Z1296⟩,(R u43 Z2251 43),Z3635⟩,⟨⟨Z372,(R Z5185 u78 78),Z372,Z372⟩,⟨Z1579,(R (R Z7004 u30 30) u94 94),Z1579,Z1579⟩,(R u113 Z2614 113),(R (R Z4128 u78 78) u84 84)⟩,⟨⟨(R u92 Z605 92),(R Z5388 u84 84),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1862,(R (R Z7374 u16 16) u80 80),Z1862,Z1862⟩,(R (R u56 Z2865 56) u64 64),Z4588⟩,⟨⟨(R Z1015 u28 28),(R (R Z5557 u23 23) u87 87),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R Z2048 u111 111),Z7682,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u128 Z3241 128),Z4863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4923 u23 23) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,Z5603,Z1114,Z1114⟩,⟨Z2079,Z7833,Z2079,Z2079⟩,Z3417⟩,⟨⟨Z247,(R (R (R Z5103 u23 23) u78 78) u87 87),Z247,Z247⟩,⟨(R Z1358 u94 94),Z5841,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u46 (R u45 Z2337 45) 46),Z3829⟩,⟨⟨(R u65 Z446 65),Z5241,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z7186 u16 16) u80 80),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R u113 Z2719 113),(R (R Z4198 u23 23) u87 87)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z5429 u23 23) u87 87),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1886,(R (R Z7425 u30 30) u94 94),Z1886,Z1886⟩,Z2991,(R (R (R Z4754 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4978 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1147 u94 94),Z5645,(R Z1147 u94 94),(R Z1147 u94 94)⟩,Z2197,Z3488⟩,⟨⟨(R Z297 u78 78),(R Z5126 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u92 Z1440 92),Z6790,(R u92 Z1440 92),(R u92 Z1440 92)⟩,(R u113 Z2514 113),Z3875⟩,⟨⟨(R Z507 u78 78),Z5290,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1769,(R (R Z7302 u16 16) u80 80),Z1769,Z1769⟩,Z2780,(R (R Z4396 u23 23) u87 87)⟩,⟨⟨Z926,(R (R Z5512 u23 23) u87 87),Z926,Z926⟩,⟨Z1975,Z7506,Z1975,Z1975⟩,(R Z3047 u124 124),(R Z4797 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5042,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5712,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,(R u107 Z2230 107),Z3578⟩,⟨⟨(R Z351 u87 87),(R Z5152 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1510,(R (R Z6919 u16 16) u80 80),Z1510,Z1510⟩,(R u113 Z2555 113),Z4048⟩,⟨⟨(R u107 Z558 107),(R Z5344 u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u107 Z1819 107),(R (R Z7339 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u56 Z2841 56),Z4524⟩,⟨⟨Z990,(R (R Z5536 u23 23) u87 87),Z990,Z990⟩,⟨Z2026,(R (R Z7653 u30 30) u94 94),Z2026,Z2026⟩,Z3158,Z4844⟩⟩,⟨⟨⟨Z189,(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),Z189,Z189⟩,⟨Z1307,Z5791,Z1307,Z1307⟩,(R u107 Z2272 107),Z3656⟩,⟨⟨Z385,(R Z5196 u84 84),Z385,Z385⟩,⟨Z1588,Z7027,Z1588,Z1588⟩,Z2628,(R Z4142 u78 78)⟩,⟨⟨(R u109 Z657 109),(R Z5396 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1867,(R (R Z7383 u16 16) u80 80),Z1867,Z1867⟩,(R u113 Z2924 113),Z4620⟩,⟨⟨Z1077,(R (R Z5561 u23 23) u87 87),Z1077,Z1077⟩,⟨(R u56 Z2052 56),(R (R Z7772 u30 30) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u128 Z3293 128),Z4881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4947 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1127,Z5616,Z1127,Z1127⟩,Z2086,Z3434⟩,⟨⟨Z267,(R (R (R Z5107 u23 23) u78 78) u87 87),Z267,Z267⟩,⟨(R Z1384 u28 28),(R (R Z6732 u16 16) u80 80),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3848⟩,⟨⟨Z471,Z5253,Z471,Z471⟩,⟨(R u92 Z1656 92),(R (R Z7239 u30 30) u94 94),(R u92 Z1656 92),(R u92 Z1656 92)⟩,Z2731,(R (R (R Z4258 u23 23) u84 84) u87 87)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5456,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1918 109),(R (R Z7453 u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2995 u124 124),(R Z4760 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5001,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u56 Z1216 56),Z5678,(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R (R Z2204 u105 105) u110 110),Z3501⟩,⟨⟨Z309,(R Z5132 u78 78),Z309,Z309⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),Z6803,(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,(R u113 Z2518 113),Z3883⟩,⟨⟨Z512,Z5301,Z512,Z512⟩,⟨Z1774,(R (R Z7312 u16 16) u80 80),Z1774,Z1774⟩,(R Z2784 u120 120),(R (R Z4414 u23 23) u87 87)⟩,⟨⟨(R Z932 u84 84),(R (R Z5516 u23 23) u87 87),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1985,Z7557,Z1985,Z1985⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R Z4813 u23 23) u87 87)⟩⟩,⟨⟨⟨Z158,Z5056,Z158,Z158⟩,⟨Z1279,Z5736,Z1279,Z1279⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3595⟩,⟨⟨Z356,(R Z5164 u78 78),Z356,Z356⟩,⟨(R Z1516 u94 94),(R (R Z6928 u16 16) u80 80),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u49 Z2579 49),Z4088⟩,⟨⟨(R Z587 u16 16),(R Z5362 u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1833,(R (R Z7348 u16 16) u80 80),Z1833,Z1833⟩,(R u56 Z2847 56),Z4548⟩,⟨⟨Z996,(R (R Z5543 u23 23) u87 87),Z996,Z996⟩,⟨Z2034,(R (R Z7657 u30 30) u94 94),Z2034,Z2034⟩,(R u128 Z3195 128),Z4851⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R Z5079 u78 78) u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1327,Z5800,Z1327,Z1327⟩,(R Z2294 u124 124),Z3684⟩,⟨⟨Z392,(R (R Z5208 u23 23) u87 87),Z392,Z392⟩,⟨Z1602,(R (R Z7065 u16 16) u80 80),Z1602,Z1602⟩,(R u60 Z2648 60),(R Z4150 u78 78)⟩,⟨⟨(R u109 Z664 109),(R Z5403 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1874,(R (R Z7389 u16 16) u80 80),Z1874,Z1874⟩,(R Z2942 u105 105),Z4676⟩,⟨⟨Z1093,(R (R Z5571 u23 23) u87 87),Z1093,Z1093⟩,⟨Z2058,(R (R Z7782 u30 30) u94 94),Z2058,Z2058⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128),Z4897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4908 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1099,(R (R Z5580 u23 23) u87 87),Z1099,Z1099⟩,⟨Z2064,(R (R Z7789 u30 30) u94 94),Z2064,Z2064⟩,Z3322⟩,⟨⟨(R u65 Z227 65),(R (R Z5087 u78 78) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 Z1337 92),Z5818,(R u92 Z1337 92),(R u92 Z1337 92)⟩,(R u46 (R u45 Z2330 45) 46),Z3760⟩,⟨⟨Z402,(R (R Z5224 u23 23) u87 87),Z402,Z402⟩,⟨Z1617,Z7158,Z1617,Z1617⟩,(R u49 Z2688 49),(R Z4162 u78 78)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R Z5420 u23 23) u87 87),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1879,Z7399,Z1879,Z1879⟩,Z2965,Z4732⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4967 u23 23) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1137,Z5627,Z1137,Z1137⟩,(R Z2098 u120 120),Z3452⟩,⟨⟨Z283,(R (R (R Z5114 u23 23) u78 78) u87 87),Z283,Z283⟩,⟨(R u92 Z1390 92),(R (R Z6771 u16 16) u80 80),(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R u113 Z2507 113),Z3861⟩,⟨⟨Z488,Z5268,Z488,Z488⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7288,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2754,(R (R Z4376 u23 23) u87 87)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5483,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1936 109),(R (R Z7459 u30 30) u94 94),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u60 (R u43 Z3009 43) 60),Z4772⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5023,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u56 Z1221 56),Z5696,(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u43 Z2214 43),Z3553⟩,⟨⟨Z335,(R Z5140 u78 78),Z335,Z335⟩,⟨Z1466,Z6858,Z1466,Z1466⟩,(R u49 Z2530 49),(R (R Z3996 u23 23) u87 87)⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5329 u23 23) u84 84) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1780,(R (R (R (R Z7323 u16 16) u30 30) u80 80) u94 94),Z1780,Z1780⟩,Z2827,Z4452⟩,⟨⟨(R Z962 u23 23),(R (R Z5524 u23 23) u87 87),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R Z1994 u110 110),(R (R Z7600 u30 30) u94 94),(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R u109 Z3141 109),(R (R Z4818 u23 23) u87 87)⟩⟩,⟨⟨⟨Z174,(R Z5062 u78 78),Z174,Z174⟩,⟨Z1287,Z5754,Z1287,Z1287⟩,(R u60 (R u43 Z2248 43) 60),Z3618⟩,⟨⟨Z365,(R Z5171 u78 78),Z365,Z365⟩,⟨Z1575,Z6976,Z1575,Z1575⟩,(R u113 Z2605 113),(R Z4122 u78 78)⟩,⟨⟨Z593,(R Z5381 u84 84),Z593,Z593⟩,⟨Z1858,(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),Z1858,Z1858⟩,(R u56 Z2859 56),Z4570⟩,⟨⟨Z1008,(R (R Z5550 u23 23) u87 87),Z1008,Z1008⟩,⟨(R Z2044 u111 111),Z7675,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64),Z4859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4916 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1107,Z5596,Z1107,Z1107⟩,⟨(R u56 Z2069 56),Z7804,(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3375⟩,⟨⟨(R u65 Z237 65),(R Z5095 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1348 92),Z5826,(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u46 (R u45 Z2334 45) 46),Z3823⟩,⟨⟨(R u1 Z414 1),(R (R Z5230 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1623 u87 87),(R (R Z7181 u16 16) u80 80),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u113 Z2713 113),(R Z4184 u78 78)⟩,⟨⟨Z764,(R (R Z5424 u23 23) u87 87),Z764,Z764⟩,⟨Z1883,Z7406,Z1883,Z1883⟩,Z2982,Z4749⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4971 u23 23) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1144,Z5636,Z1144,Z1144⟩,Z2155,Z3464⟩,⟨⟨Z292,(R Z5119 u78 78),Z292,Z292⟩,⟨(R u92 Z1394 92),(R (R Z6784 u30 30) u94 94),(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u113 Z2511 113),Z3866⟩,⟨⟨Z501,Z5280,Z501,Z501⟩,⟨Z1742,(R (R Z7299 u16 16) u80 80),Z1742,Z1742⟩,Z2777,(R (R Z4384 u23 23) u87 87)⟩,⟨⟨Z904,(R (R Z5509 u23 23) u87 87),Z904,Z904⟩,⟨Z1970,Z7480,Z1970,Z1970⟩,(R u107 Z3042 107),(R (R (R Z4785 u23 23) u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5034,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),Z5708,(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,(R (R u43 (R Z2225 u41 41) 43) u47 47),Z3570⟩,⟨⟨Z348,(R Z5147 u78 78),Z348,Z348⟩,⟨Z1506,(R (R Z6885 u16 16) u80 80),Z1506,Z1506⟩,(R u113 Z2552 113),Z4016⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5338 u23 23) u84 84) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u43 Z1789 43),(R (R Z7335 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R Z2836 u87 87) u120 120),Z4496⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5532 u23 23) u87 87),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R (R Z2018 u37 37) u47 47),Z7618,(R (R Z2018 u37 37) u47 47),(R (R Z2018 u37 37) u47 47)⟩,(R u109 Z3150 109),(R (R Z4825 u23 23) u87 87)⟩⟩,⟨⟨⟨Z182,(R Z5067 u78 78),Z182,Z182⟩,⟨Z1302,Z5781,Z1302,Z1302⟩,(R u60 (R u43 Z2252 43) 60),Z3637⟩,⟨⟨(R Z377 u16 16),(R Z5186 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1582,(R (R Z7005 u30 30) u94 94),Z1582,Z1582⟩,(R u113 Z2616 113),(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨(R u92 Z607 92),(R Z5389 u84 84),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1863,(R (R Z7377 u16 16) u80 80),Z1863,Z1863⟩,(R (R u56 Z2866 56) u64 64),Z4600⟩,⟨⟨(R Z1065 u23 23),(R (R Z5558 u23 23) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2049,(R (R Z7703 u30 30) u94 94),Z2049,Z2049⟩,(R u128 Z3242 128),Z4874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4931,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1122,Z5606,Z1122,Z1122⟩,⟨Z2080,Z7834,Z2080,Z2080⟩,Z3418⟩,⟨⟨Z261,(R (R (R Z5104 u23 23) u78 78) u87 87),Z261,Z261⟩,⟨Z1360,Z5855,Z1360,Z1360⟩,(R u46 (R u45 Z2338 45) 46),Z3830⟩,⟨⟨(R u65 Z449 65),Z5242,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7193 u30 30) u94 94),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2720 113),(R (R Z4200 u23 23) u87 87)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z5430 u23 23) u87 87),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1887,Z7428,Z1887,Z1887⟩,Z2992,(R Z4755 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4989,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1201,Z5646,Z1201,Z1201⟩,Z2201,Z3491⟩,⟨⟨(R Z298 u78 78),(R Z5127 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1442 92),Z6794,(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u113 Z2515 113),Z3880⟩,⟨⟨(R Z508 u78 78),Z5293,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1770,(R (R Z7305 u16 16) u80 80),Z1770,Z1770⟩,(R Z2781 u120 120),(R (R Z4400 u23 23) u87 87)⟩,⟨⟨Z927,(R (R Z5513 u23 23) u87 87),Z927,Z927⟩,⟨Z1979,Z7507,Z1979,Z1979⟩,(R (R u60 Z3073 60) u64 64),(R (R Z4799 u23 23) u87 87)⟩⟩,⟨⟨⟨Z139,Z5045,Z139,Z139⟩,⟨Z1254,Z5723,Z1254,Z1254⟩,(R u107 Z2238 107),Z3579⟩,⟨⟨(R Z352 u87 87),(R Z5156 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1513 u94 94),(R (R Z6920 u16 16) u80 80),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u113 Z2556 113),(R Z4052 u78 78)⟩,⟨⟨Z559,(R Z5345 u84 84),Z559,Z559⟩,⟨(R u107 Z1827 107),(R (R Z7340 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u56 Z2843 56),Z4532⟩,⟨⟨Z992,(R (R Z5537 u23 23) u87 87),Z992,Z992⟩,⟨Z2028,(R (R Z7654 u30 30) u94 94),Z2028,Z2028⟩,(R (R (R Z3180 u30 30) u61 61) u64 64),Z4847⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5075 u78 78) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1315,Z5794,Z1315,Z1315⟩,(R u107 Z2273 107),Z3658⟩,⟨⟨Z386,(R Z5199 u84 84),Z386,Z386⟩,⟨Z1591,(R (R Z7056 u16 16) u80 80),Z1591,Z1591⟩,(R u60 (R u56 Z2645 56) 60),(R Z4144 u78 78)⟩,⟨⟨(R u109 Z659 109),(R Z5398 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1869,(R (R Z7384 u16 16) u80 80),Z1869,Z1869⟩,(R u113 Z2928 113),Z4628⟩,⟨⟨(R Z1089 u87 87),(R (R Z5564 u23 23) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u56 Z2055 56),(R (R Z7773 u30 30) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u128 Z3294 128),Z4882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4952 u23 23) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,Z5617,Z1128,Z1128⟩,Z2088,Z3436⟩,⟨⟨Z271,(R (R (R Z5108 u23 23) u78 78) u87 87),Z271,Z271⟩,⟨(R Z1385 u28 28),(R (R Z6739 u30 30) u94 94),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u128 Z2478 128),Z3854⟩,⟨⟨Z472,Z5259,Z472,Z472⟩,⟨(R u128 (R u92 Z1658 92) 128),(R (R Z7257 u30 30) u94 94),(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,Z2734,(R Z4274 u84 84)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5458,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1924 109),(R (R Z7455 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2996 u124 124),(R Z4761 u78 78)⟩⟩,⟨⟨⟨Z87,Z5006,Z87,Z87⟩,⟨(R u56 Z1217 56),Z5682,(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R Z2205 u105 105),Z3512⟩,⟨⟨Z328,(R Z5133 u78 78),Z328,Z328⟩,⟨(R (R u92 Z1462 92) u124 124),(R (R Z6820 u30 30) u94 94),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,(R u113 Z2519 113),Z3884⟩,⟨⟨(R u43 Z519 43),Z5306,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1775,(R (R Z7314 u16 16) u80 80),Z1775,Z1775⟩,Z2785,(R (R Z4416 u23 23) u87 87)⟩,⟨⟨(R Z933 u84 84),(R (R Z5519 u23 23) u87 87),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1988,Z7558,Z1988,Z1988⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R Z4814 u23 23) u87 87)⟩⟩,⟨⟨⟨Z159,(R (R Z5057 u78 78) u84 84),Z159,Z159⟩,⟨Z1281,Z5738,Z1281,Z1281⟩,Z2242,Z3614⟩,⟨⟨Z357,(R Z5165 u78 78),Z357,Z357⟩,⟨(R Z1517 u94 94),(R (R Z6929 u16 16) u80 80),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2588 49),Z4092⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5364 u84 84),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1837,(R (R (R (R Z7362 u16 16) u30 30) u80 80) u94 94),Z1837,Z1837⟩,(R u56 Z2850 56),Z4552⟩,⟨⟨Z999,(R (R Z5544 u23 23) u87 87),Z999,Z999⟩,⟨Z2035,(R (R Z7658 u30 30) u94 94),Z2035,Z2035⟩,(R (R Z3209 u94 94) u110 110),Z4852⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5080 u78 78) u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1330 u28 28) u30 30),Z5801,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,(R u109 Z2325 109),Z3686⟩,⟨⟨Z395,Z5211,Z395,Z395⟩,⟨Z1604,(R (R Z7109 u30 30) u94 94),Z1604,Z1604⟩,(R (R Z2675 u120 120) u124 124),(R Z4152 u78 78)⟩,⟨⟨(R Z665 u78 78),(R Z5410 u84 84),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1875,(R (R Z7390 u16 16) u80 80),Z1875,Z1875⟩,Z2946,Z4688⟩,⟨⟨(R Z1094 u87 87),(R (R Z5572 u23 23) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u56 Z2059 56),(R (R Z7783 u30 30) u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128),Z4903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4909 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1101,(R (R Z5586 u23 23) u87 87),Z1101,Z1101⟩,⟨(R u56 Z2065 56),(R (R Z7791 u30 30) u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3326⟩,⟨⟨(R u65 Z231 65),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1342,Z5821,Z1342,Z1342⟩,(R u46 (R u45 Z2331 45) 46),Z3761⟩,⟨⟨(R Z403 u80 80),(R (R Z5226 u23 23) u87 87),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1619 u87 87),Z7160,(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u49 Z2694 49),(R Z4166 u78 78)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z5421 u23 23) u87 87),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1880,(R (R Z7402 u30 30) u94 94),Z1880,Z1880⟩,Z2971,(R Z4733 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4968 u23 23) u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,Z5630,Z1140,Z1140⟩,(R Z2099 u120 120),Z3460⟩,⟨⟨Z285,(R Z5115 u78 78),Z285,Z285⟩,⟨(R u92 Z1391 92),(R (R Z6774 u16 16) u80 80),(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u113 Z2508 113),Z3862⟩,⟨⟨Z489,Z5269,Z489,Z489⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7294 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2768,(R (R Z4378 u23 23) u87 87)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5487,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1939,Z7463,Z1939,Z1939⟩,(R u43 Z3018 43),Z4773⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5024,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1241,Z5700,Z1241,Z1241⟩,(R u43 Z2222 43),Z3555⟩,⟨⟨Z341,(R Z5141 u78 78),Z341,Z341⟩,⟨Z1477,Z6869,Z1477,Z1477⟩,(R u113 Z2549 113),Z4008⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5330 u23 23) u84 84) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1781,(R (R Z7327 u16 16) u80 80),Z1781,Z1781⟩,Z2830,Z4480⟩,⟨⟨Z982,(R (R Z5526 u23 23) u87 87),Z982,Z982⟩,⟨(R Z1995 u110 110),(R (R Z7601 u30 30) u94 94),(R Z1995 u110 110),(R Z1995 u110 110)⟩,(R u109 Z3143 109),(R (R Z4820 u23 23) u87 87)⟩⟩,⟨⟨⟨Z176,(R Z5064 u78 78),Z176,Z176⟩,⟨Z1292,Z5761,Z1292,Z1292⟩,(R u43 Z2249 43),Z3619⟩,⟨⟨Z366,(R Z5172 u78 78),Z366,Z366⟩,⟨Z1576,(R (R Z7001 u30 30) u94 94),Z1576,Z1576⟩,(R u113 Z2612 113),(R Z4124 u78 78)⟩,⟨⟨(R u92 Z594 92),(R Z5382 u84 84),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1859,(R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94),Z1859,Z1859⟩,(R (R u56 Z2861 56) u64 64),Z4584⟩,⟨⟨(R Z1011 u28 28),(R (R Z5551 u23 23) u87 87),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R Z2046 u111 111),Z7678,(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R (R Z3236 u47 47) u64 64),Z4860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4919 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,Z5597,Z1108,Z1108⟩,⟨Z2076,Z7805,Z2076,Z2076⟩,Z3392⟩,⟨⟨(R u65 Z239 65),(R Z5097 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1349 92),Z5830,(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u46 (R u45 Z2335 45) 46),Z3826⟩,⟨⟨(R u65 Z437 65),(R (R Z5233 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1625,(R (R Z7183 u16 16) u80 80),Z1625,Z1625⟩,(R u113 Z2714 113),(R Z4186 u78 78)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z5425 u23 23) u87 87),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1884,Z7408,Z1884,Z1884⟩,Z2989,Z4750⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4974 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1145 u94 94),Z5638,(R Z1145 u94 94),(R Z1145 u94 94)⟩,Z2175,Z3465⟩,⟨⟨(R Z294 u78 78),(R Z5120 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 Z1395 92),Z6785,(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u113 Z2512 113),Z3868⟩,⟨⟨Z505,Z5283,Z505,Z505⟩,⟨Z1755,(R (R Z7300 u16 16) u80 80),Z1755,Z1755⟩,Z2778,(R (R Z4388 u23 23) u87 87)⟩,⟨⟨Z906,(R (R Z5510 u23 23) u87 87),Z906,Z906⟩,⟨Z1972,(R (R Z7492 u30 30) u94 94),Z1972,Z1972⟩,(R u107 Z3044 107),(R Z4789 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5035,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5709,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,(R u107 Z2228 107),Z3572⟩,⟨⟨(R Z349 u87 87),(R Z5150 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1507,(R (R Z6892 u30 30) u94 94),Z1507,Z1507⟩,(R u113 Z2553 113),Z4044⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5339 u23 23) u84 84) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u107 Z1815 107),(R (R Z7337 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R Z2837 u87 87) u120 120),Z4508⟩,⟨⟨(R Z986 u84 84),(R (R Z5533 u23 23) u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z2020 u37 37) u47 47),(R (R Z7634 u30 30) u94 94),(R (R Z2020 u37 37) u47 47),(R (R Z2020 u37 37) u47 47)⟩,(R u109 Z3151 109),Z4833⟩⟩,⟨⟨⟨Z185,(R Z5068 u78 78),Z185,Z185⟩,⟨Z1304,Z5782,Z1304,Z1304⟩,(R u107 Z2269 107),Z3652⟩,⟨⟨(R Z378 u16 16),(R Z5192 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1584,(R (R Z7006 u30 30) u94 94),Z1584,Z1584⟩,(R u113 Z2617 113),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨(R u92 Z611 92),(R Z5392 u84 84),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1864,(R (R Z7378 u16 16) u80 80),Z1864,Z1864⟩,(R u49 Z2902 49),Z4604⟩,⟨⟨Z1067,(R (R Z5559 u23 23) u87 87),Z1067,Z1067⟩,⟨Z2050,(R (R Z7769 u30 30) u94 94),Z2050,Z2050⟩,(R u128 Z3246 128),Z4875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4932,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1124,Z5608,Z1124,Z1124⟩,⟨Z2082,Z7837,Z2082,Z2082⟩,Z3432⟩,⟨⟨Z262,(R (R (R Z5105 u23 23) u78 78) u87 87),Z262,Z262⟩,⟨Z1371,(R (R Z6715 u16 16) u80 80),Z1371,Z1371⟩,(R u46 (R u45 Z2339 45) 46),Z3831⟩,⟨⟨(R Z455 u105 105),Z5245,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z7218 u30 30) u94 94),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u113 Z2725 113),Z4234⟩,⟨⟨(R Z776 u111 111),Z5435,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1888,Z7429,Z1888,Z1888⟩,(R Z2993 u124 124),(R Z4756 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4997,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 Z1214 56),Z5652,(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R (R Z2202 u105 105) u110 110),Z3498⟩,⟨⟨(R Z299 u78 78),(R Z5129 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u92 Z1445 92),Z6798,(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u113 Z2516 113),Z3881⟩,⟨⟨(R Z510 u78 78),Z5296,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1771,(R (R Z7308 u16 16) u80 80),Z1771,Z1771⟩,(R Z2782 u120 120),(R (R Z4402 u23 23) u87 87)⟩,⟨⟨(R Z930 u84 84),(R (R Z5514 u23 23) u87 87),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1981,Z7541,Z1981,Z1981⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64),Z4802⟩⟩,⟨⟨⟨Z141,Z5049,Z141,Z141⟩,⟨Z1255,Z5727,Z1255,Z1255⟩,(R u107 Z2239 107),Z3589⟩,⟨⟨Z353,(R Z5157 u78 78),Z353,Z353⟩,⟨(R Z1514 u94 94),(R (R (R (R Z6923 u16 16) u30 30) u80 80) u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u113 Z2557 113),(R (R Z4068 u23 23) u87 87)⟩,⟨⟨Z565,(R Z5347 u84 84),Z565,Z565⟩,⟨(R u107 Z1828 107),(R (R Z7341 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u56 Z2844 56),Z4534⟩,⟨⟨Z993,(R (R Z5540 u23 23) u87 87),Z993,Z993⟩,⟨Z2029,(R (R Z7655 u30 30) u94 94),Z2029,Z2029⟩,(R u128 Z3185 128),Z4849⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5076 u78 78) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1316,Z5795,Z1316,Z1316⟩,(R u107 Z2275 107),Z3680⟩,⟨⟨Z389,(R Z5203 u84 84),Z389,Z389⟩,⟨Z1599,(R (R (R (R Z7059 u16 16) u30 30) u80 80) u94 94),Z1599,Z1599⟩,(R u60 (R u56 Z2646 56) 60),(R Z4146 u78 78)⟩,⟨⟨(R u109 Z660 109),(R Z5401 u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1870,(R (R Z7385 u16 16) u80 80),Z1870,Z1870⟩,(R u113 Z2934 113),Z4644⟩,⟨⟨(R Z1090 u87 87),(R (R Z5565 u23 23) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2056,(R (R Z7774 u30 30) u94 94),Z2056,Z2056⟩,(R u128 Z3300 128),Z4887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4955,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1131,Z5623,Z1131,Z1131⟩,Z2090,Z3437⟩,⟨⟨Z273,(R (R (R Z5109 u23 23) u78 78) u87 87),Z273,Z273⟩,⟨(R u92 Z1387 92),(R (R Z6764 u16 16) u80 80),(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R (R (R Z2483 u80 80) u110 110) u111 111),Z3858⟩,⟨⟨Z475,Z5260,Z475,Z475⟩,⟨(R u128 Z1660 128),(R (R Z7260 u30 30) u94 94),(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u56 Z2748 56),Z4340⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5459,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1925 109),(R (R Z7456 u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2998 u124 124),(R Z4763 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5007,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1218,Z5685,Z1218,Z1218⟩,(R (R Z2206 u105 105) u110 110),Z3515⟩,⟨⟨Z330,(R Z5136 u78 78),Z330,Z330⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),Z6824,(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,(R u113 Z2521 113),Z3885⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5313 u23 23) u84 84) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1777,(R (R Z7315 u16 16) u80 80),Z1777,Z1777⟩,(R Z2786 u120 120),(R (R Z4418 u23 23) u87 87)⟩,⟨⟨Z934,(R (R Z5520 u23 23) u87 87),Z934,Z934⟩,⟨(R Z1990 u110 110),(R (R Z7569 u30 30) u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R u109 Z3134 109),(R (R Z4815 u23 23) u87 87)⟩⟩,⟨⟨⟨Z160,(R (R (R Z5059 u23 23) u78 78) u87 87),Z160,Z160⟩,⟨Z1283,Z5741,Z1283,Z1283⟩,(R u60 (R u43 Z2245 43) 60),Z3615⟩,⟨⟨Z359,(R Z5166 u78 78),Z359,Z359⟩,⟨Z1518,(R (R Z6937 u30 30) u94 94),Z1518,Z1518⟩,(R u113 Z2602 113),Z4100⟩,⟨⟨(R Z589 u28 28),(R Z5368 u84 84),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1849,(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),Z1849,Z1849⟩,(R u56 Z2852 56),Z4558⟩,⟨⟨Z1001,(R (R Z5545 u23 23) u87 87),Z1001,Z1001⟩,⟨Z2038,Z7662,Z2038,Z2038⟩,Z3211,Z4854⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5081 u78 78) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1333 u28 28) u30 30),Z5805,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,(R u109 Z2326 109),Z3719⟩,⟨⟨Z398,Z5221,Z398,Z398⟩,⟨Z1610,Z7113,Z1610,Z1610⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z4156 u78 78)⟩,⟨⟨(R (R (R Z692 u13 13) u16 16) u30 30),(R Z5411 u84 84),(R (R (R Z692 u13 13) u16 16) u30 30),(R (R (R Z692 u13 13) u16 16) u30 30)⟩,⟨Z1876,(R (R Z7392 u16 16) u80 80),Z1876,Z1876⟩,(R u60 Z2958 60),Z4692⟩,⟨⟨Z1095,(R (R Z5575 u23 23) u87 87),Z1095,Z1095⟩,⟨Z2060,(R (R Z7784 u30 30) u94 94),Z2060,Z2060⟩,(R u128 (R Z3313 u124 124) 128),(R Z4904 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22297 ok22297)
