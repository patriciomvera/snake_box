import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s40866 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2080992) (lf 8781713122063677227050) (lf 57349)) (node (lf 125906229502117) (lf 918841538581725238) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 837761893963087912) (lf 4362592287) (lf 4362592287)) (node (lf 614427) (lf 1071986467847127148) (lf 614427) (lf 614427))) (node (node (lf 2751668233) (lf 3195187) (lf 8707800059272789360708) (lf 2751668233)) (node (lf 33538124849165) (lf 711652308303462424) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486430125394151096454) (lf 7527172400960118521908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892515) (lf 792714907673067532) (lf 1892515) (lf 1892515))) (node (node (lf 5435924489) (lf 3514795) (lf 5435924489) (lf 5435924489)) (node (lf 8929043885775664726162) (lf 92363272028188) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724033677) (lf 1008919572671742016) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846266603) (lf 882802293517877262) (lf 16846266603) (lf 16846266603))) (node (node (lf 14563877001) (lf 107214597963804) (lf 14563877001) (lf 14563877001)) (node (lf 532533) (lf 756691603112132638) (lf 532533) (lf 532533)) (node (lf 1728659) (lf 1004400584444756004) (lf 1728659) (lf 1728659)) (node (lf 16443547861) (lf 936845490522816548) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1204363) (lf 3326217) (lf 1062953977476120638) (lf 1204363)) (node (lf 1035927981061849222) (lf 1008913531397734458) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 140200551833759) (lf 7822230229749414133804) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056347) (lf 6936642379230459625480) (lf 2056347) (lf 2056347))) (node (node (lf 1138699) (lf 3408193) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 6862999526919656341528) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013061) (lf 8264979114614571089974) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852564517) (lf 7674611223571009454092) (lf 7852564517) (lf 7852564517))) (node (node (lf 29139004497941) (lf 3408241) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557072917) (lf 1144008871808172060) (lf 3557072917) (lf 3557072917)) (node (lf 100949364644900102929465358) (lf 950336496316022792) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676941) (lf 8781587005880947834894) (lf 15906676941) (lf 15906676941))) (node (node (lf 33537050976269) (lf 139648916504604) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576115755) (lf 810734798640676894) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003002018649834406084) (lf 950363986388828202) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781943) (lf 9002857874867945439268) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630814725) (lf 3391773) (lf 7231970451485188653106) (lf 4630814725)) (node (lf 128104984289447) (lf 139651063988288) (lf 128104984289447) (lf 128104984289447)) (node (lf 46734412161093) (lf 900814488306450476) (lf 46734412161093) (lf 46734412161093)) (node (lf 778319) (lf 792727002032717832) (lf 778319) (lf 778319))) (node (node (lf 1946263557) (lf 3490121) (lf 1946263557) (lf 1946263557)) (node (lf 4228210703) (lf 7600896311467144855576) (lf 4228210703) (lf 4228210703)) (node (lf 7181279307) (lf 9371873831031705026614) (lf 7181279307) (lf 7181279307)) (node (lf 108203214782563847118569510) (lf 9002857861673805905932) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 810731505810817156) (lf 3219847) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322458773) (lf 1008906378532012060) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436465229) (lf 950350790235832332) (lf 5436465229) (lf 5436465229)) (node (lf 1144045712696983758) (lf 1062946279015677972) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671546511) (lf 774711505823563816) (lf 10671546511) (lf 10671546511)) (node (lf 9224227824150619963546) (lf 7600896314765679738910) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023641) (lf 127557510234216) (lf 2023641) (lf 2023641)) (node (lf 17114816699) (lf 1062946280223637542) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 8560172059089269456956) (lf 2617368583)) (node (lf 102815948431499) (lf 756688302966538264) (lf 102815948431499) (lf 102815948431499)) (node (lf 8412634141899923931268) (lf 7527091336166825705524) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843409) (lf 8560136001704948105224) (lf 1843409) (lf 1843409))) (node (node (lf 253967) (lf 3473749) (lf 253967) (lf 253967)) (node (lf 1466419) (lf 756691601501437980) (lf 1466419) (lf 1466419)) (node (lf 44535388872717) (lf 7822338323837052616762) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047028777) (lf 7674512145478718750734) (lf 7047028777) (lf 7047028777))) (node (node (lf 12282175639) (lf 837759151089598488) (lf 12282175639) (lf 12282175639)) (node (lf 135801968418983) (lf 927851479636181020) (lf 135801968418983) (lf 135801968418983)) (node (lf 663625) (lf 950349691261059092) (lf 663625) (lf 663625)) (node (lf 7852679219) (lf 9002947938064399990804) (lf 7852679219) (lf 7852679219))) (node (node (lf 1351843) (lf 98966985769012) (lf 1351843) (lf 1351843)) (node (lf 11658630518499585654812) (lf 6641602578033813061672) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 6510288969) (lf 1044951124644003900) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544902529118) (lf 1044931881982558250) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 155655) (lf 3219847) (lf 1062947380406353970) (lf 155655)) (node (lf 8412526037914533249156) (lf 1144014371850010678) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 34638576148511) (lf 918826688061112360) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810643) (lf 792710509358055432) (lf 1810643) (lf 1810643))) (node (node (lf 92919001325703) (lf 3326259) (lf 9003083079038570184784) (lf 92919001325703)) (node (lf 11068316684945203691532) (lf 6641584554839210524696) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120437257) (lf 8265060178308352278580) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 792723703766220812) (lf 1990851) (lf 1990851))) (node (node (lf 149538950184968) (lf 3260771) (lf 149538950184968) (lf 149538950184968)) (node (lf 4094074931) (lf 954855485616750620) (lf 4094074931) (lf 4094074931)) (node (lf 130306960629957) (lf 1144037459110920256) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 1071953477867782158) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946378259) (lf 4496818204) (lf 1946378259) (lf 1946378259)) (node (lf 4362412057) (lf 7822176178857304195102) (lf 4362412057) (lf 4362412057)) (node (lf 64327135043605) (lf 1098994318561935396) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 1098975077108449316) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1597587) (lf 3375377) (lf 1062957276011003972) (lf 1597587)) (node (lf 57727112241189) (lf 109955995164736) (lf 57727112241189) (lf 57727112241189)) (node (lf 139650796044446) (lf 819749694476828716) (lf 139650796044446) (lf 139650796044446)) (node (lf 6510321741) (lf 792723703497785352) (lf 6510321741) (lf 6510321741))) (node (node (lf 9597722763) (lf 3522881) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 7822230218754297856024) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502109321) (lf 927841584031465526) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241477) (lf 801737500090843148) (lf 15638241477) (lf 15638241477))) (node (node (lf 46732801187861) (lf 3506545) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325524299813) (lf 900818886352863260) (lf 64325524299813) (lf 64325524299813)) (node (lf 131405666967751) (lf 116010289004552) (lf 131405666967751) (lf 131405666967751)) (node (lf 1067481769849749676) (lf 792723704303091732) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10478164998020038606868) (lf 819744752982736926) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105016045559979) (lf 7822230222052832739358) (lf 105016045559979) (lf 105016045559979)) (node (lf 729159) (lf 1062965521945559082) (lf 729159) (lf 729159)) (node (lf 2056315) (lf 8560226089090658467876) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 9002857882564526833714) (lf 13221568645)) (node (lf 128104447385737) (lf 1008916280780783688) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681115941660810297348) (lf 1008900880973955116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827023) (lf 846773496096194568) (lf 1827023) (lf 1827023))) (node (node (lf 42334217805837) (lf 3457357) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600039) (lf 918817891968090136) (lf 7449600039) (lf 7449600039)) (node (lf 13893214411) (lf 900822184887844922) (lf 13893214411) (lf 13893214411)) (node (lf 15638257831) (lf 8781505939988143390732) (lf 15638257831) (lf 15638257831))) (node (node (lf 954862087049461892) (lf 3408255) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098977826827436180) (lf 918836583665713180) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5436465225) (lf 950357387305697292) (lf 5436465225) (lf 5436465225)) (node (lf 139654017630414) (lf 7010564470111323176980) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 105014031999119) (lf 878301994438541356) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738222026805) (lf 918821190502973470) (lf 35738222026805) (lf 35738222026805)) (node (lf 1728663) (lf 130856045117550) (lf 1728663) (lf 1728663)) (node (lf 2056429) (lf 8707718977986822127654) (lf 2056429) (lf 2056429)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 8781587031169715273788) (lf 11208302727)) (node (lf 837764100167843978) (lf 837753097467166744) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302198343) (lf 9371765743541136310324) (lf 5302198343) (lf 5302198343)) (node (lf 942183) (lf 8560226073697495678984) (lf 942183) (lf 942183))) (node (node (lf 5301854223) (lf 3473751) (lf 5301854223) (lf 5301854223)) (node (lf 92487031301390908245950482) (lf 837756396002066460) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827939109294114947140) (lf 8265096210403906191418) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108541542600) (lf 8781388847497343172622) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12282224791) (lf 927848735823216664) (lf 12282224791) (lf 12282224791)) (node (lf 1107986125593821334) (lf 927853678659469340) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709085573321) (lf 950357387842568212) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443662515) (lf 8560036937906308562980) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351717) (lf 927848737702264884) (lf 1351717) (lf 1351717)) (node (lf 12685107381) (lf 7527046293573482151976) (lf 12685107381) (lf 12685107381)) (node (lf 729113) (lf 1098994320172548156) (lf 729113) (lf 729113)) (node (lf 115457101795695841518534718) (lf 9002812842170206535722) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 882808892869345340) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 102259078201402) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216705567) (lf 1144006672785080360) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827019) (lf 8781280757807751200776) (lf 1827019) (lf 1827019))) (node (node (lf 110511187370117) (lf 3359035) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390292621) (lf 7822176175558769311768) (lf 97318390292621) (lf 97318390292621)) (node (lf 99135754527527676485877768) (lf 8265096207105371308084) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876069) (lf 8707601870102859120652) (lf 1876069) (lf 1876069))) (node (node (lf 10403094675) (lf 3178861) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834789) (lf 819749693805658140) (lf 33538661834789) (lf 33538661834789)) (node (lf 8117504253868195217548) (lf 8265069198701746569292) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 7674692289463813898254) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3959676955) (lf 112161125400604) (lf 3959676955) (lf 3959676955)) (node (lf 11511056562061215858712) (lf 6862963501421172195358) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 102762974708232082422267924) (lf 122607359016998) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974903) (lf 8560090981101837107236) (lf 974903) (lf 974903)))) (node (node (node (lf 1409359877) (lf 3490065) (lf 1071971072335528016) (lf 1409359877)) (node (lf 2751766537) (lf 112163272884288) (lf 2751766537) (lf 2751766537)) (node (lf 1597507) (lf 7822239236948668891180) (lf 1597507) (lf 1597507)) (node (lf 6241755165) (lf 8707601867903835865096) (lf 6241755165) (lf 6241755165))) (node (node (lf 10403045515) (lf 3260741) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 7379517368183718068248) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262142083443769540) (lf 7527172402059630149686) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676901) (lf 936845488912203788) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840616371656237060) (lf 3375481) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103915996995733) (lf 1008905279020367900) (lf 103915996995733) (lf 103915996995733)) (node (lf 131405532684431) (lf 950363984107126792) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735119) (lf 7674584206371291693076) (lf 8523735119) (lf 8523735119))) (node (node (lf 1302559) (lf 107212987432990) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 7379517371482252951582) (lf 105015911276715) (lf 105015911276715)) (node (lf 679959) (lf 116011094638652) (lf 679959) (lf 679959)) (node (lf 8255332411) (lf 9003056033251550101540) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 11074183301) (lf 3490079) (lf 8781695112063214223410) (lf 11074183301)) (node (lf 8560081976655523119240) (lf 1144026468625399884) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 112713432342661) (lf 9371846803936382615596) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 1062946278210371592) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 94567463469188) (lf 3408207) (lf 94567463469188) (lf 94567463469188)) (node (lf 1360147564766511142) (lf 1143997876692058136) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 13893197963) (lf 1008908577555349562) (lf 13893197963) (lf 13893197963)) (node (lf 16577781927) (lf 8707800028486463782924) (lf 16577781927) (lf 16577781927))) (node (node (lf 3691192343) (lf 3539327) (lf 3691192343) (lf 3691192343)) (node (lf 4228309043) (lf 1144016568389681180) (lf 4228309043) (lf 4228309043)) (node (lf 53331750395977) (lf 950373879980359692) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449944145) (lf 7674692292762348781588) (lf 7449944145) (lf 7449944145))) (node (node (lf 15033680024) (lf 107213926957100) (lf 15033680024) (lf 15033680024)) (node (lf 33539064504349) (lf 1144001175226941470) (lf 33539064504349) (lf 33539064504349)) (node (lf 1630359) (lf 950363986925699122) (lf 1630359) (lf 1630359)) (node (lf 2007261) (lf 8707908129171172032550) (lf 2007261) (lf 2007261)))) (node (node (node (lf 13355835527) (lf 3391789) (lf 8781713131959281877052) (lf 13355835527)) (node (lf 1053944578863022218) (lf 927825091356753944) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6912794631) (lf 8264979113515059462196) (lf 6912794631) (lf 6912794631)) (node (lf 1892581) (lf 8781695088973470040072) (lf 1892581) (lf 1892581))) (node (node (lf 927828394254614662) (lf 3440987) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 133602945179827) (lf 927828389891653660) (lf 133602945179827) (lf 133602945179827)) (node (lf 100344827939109294114897932) (lf 954873077803057216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108407095464) (lf 8707610878401625505806) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1677910025) (lf 107212987154460) (lf 1677910025) (lf 1677910025)) (node (lf 3691421721) (lf 954876376337989660) (lf 3691421721) (lf 3691421721)) (node (lf 123159329751244) (lf 1044951121959649300) (lf 123159329751244) (lf 123159329751244)) (node (lf 2007157) (lf 6936741473815424745508) (lf 2007157) (lf 2007157))) (node (node (lf 88255274414891845003001860) (lf 837769590141796387) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 810740296198815784) (lf 1564735) (lf 1564735)) (node (lf 15101272265) (lf 950373883738456132) (lf 15101272265) (lf 15101272265)) (node (lf 17114783983) (lf 7231979454286396899370) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 1071960077219250236) (lf 1138823)) (node (lf 127005875298439) (lf 954865381221548067) (lf 127005875298439) (lf 127005875298439)) (node (lf 8523341855) (lf 9371900844932887904296) (lf 8523341855) (lf 8523341855)) (node (lf 2056403) (lf 7674485120582419595272) (lf 2056403) (lf 2056403))) (node (node (lf 900803497552822404) (lf 3244349) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130303739125925) (lf 6862963498122637312024) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 7379535399074901999670) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 8560036924712169029644) (lf 7852630117) (lf 7852630117))) (node (node (lf 12013756563) (lf 3309933) (lf 12013756563) (lf 12013756563)) (node (lf 64324987412501) (lf 918828887084204060) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898083468) (lf 8265096221399022469198) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429720636300764741676) (lf 8707718964792682594318) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12550627475) (lf 116559171977244) (lf 12550627475) (lf 12550627475)) (node (lf 67624193466427) (lf 7822194193255813709854) (lf 67624193466427) (lf 67624193466427)) (node (lf 134704738771093) (lf 116010289283114) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783987) (lf 7010609514903689986084) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 1099005864239333480) (lf 2483134469)) (node (lf 97318121824421) (lf 116561319460928) (lf 97318121824421) (lf 97318121824421)) (node (lf 1614019) (lf 7379535393577343860780) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 7674593206973476683784) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624500363) (lf 3375433) (lf 13624500363) (lf 13624500363)) (node (lf 8707709976289488437388) (lf 9371765728147973521432) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560262142083443769480) (lf 8265060179407863906358) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892455) (lf 1098975075497836556) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190661) (lf 3473785) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573461) (lf 900819985864507420) (lf 134702322573461) (lf 134702322573461)) (node (lf 8781650092566125265038) (lf 936823495659749384) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735143) (lf 801737500627714068) (lf 8523735143) (lf 8523735143))) (node (node (lf 10551960982613777367054) (lf 954852741804097566) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 102816351084699) (lf 9371765731446508404766) (lf 102816351084699) (lf 102816351084699)) (node (lf 103367511432038938879508502) (lf 116011631509572) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056427) (lf 792727004045983782) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1105927) (lf 3227941) (lf 8560145037491505184828) (lf 1105927)) (node (lf 1400875) (lf 1008922877850550356) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 9371900847131911159852) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305041) (lf 9002812823478508863496) (lf 15101305041) (lf 15101305041))) (node (node (lf 112161729912964) (lf 3539279) (lf 112161729912964) (lf 112161729912964)) (node (lf 11879678120) (lf 9371864807339775852568) (lf 11879678120) (lf 11879678120)) (node (lf 59928551710789) (lf 7822320309438543102010) (lf 59928551710789) (lf 59928551710789)) (node (lf 860263) (lf 8781695091172493295628) (lf 860263) (lf 860263))) (node (node (lf 3691175943) (lf 810737553325326360) (lf 3691175943) (lf 3691175943)) (node (lf 105015642841255) (lf 116553870213148) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510223437) (lf 950352989393338382) (lf 6510223437) (lf 6510223437)) (node (lf 202317522370640) (lf 8560145015501272629268) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 303139) (lf 1144021519279570988) (lf 303139) (lf 303139)) (node (lf 35738221912093) (lf 7822347315643144585246) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510288981) (lf 1098994319501459506) (lf 6510288981) (lf 6510288981)) (node (lf 1810621) (lf 846773498377895978) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1122313) (lf 3440943) (lf 8781587032269226901566) (lf 1122313)) (node (lf 59926403964965) (lf 6198817661073102192664) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512007) (lf 927840484519837748) (lf 13490512007) (lf 13490512007)) (node (lf 1876131) (lf 792711609138135052) (lf 1876131) (lf 1876131))) (node (node (lf 927828394254614662) (lf 3408225) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 133603213631667) (lf 774711497837576220) (lf 133603213631667) (lf 133603213631667)) (node (lf 130305886871749) (lf 954875276826345536) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742795) (lf 8560054940210190172174) (lf 7315742795) (lf 7315742795))) (node (node (lf 84122774184073) (lf 98966985670684) (lf 84122774184073) (lf 84122774184073)) (node (lf 532535) (lf 1144037459110920220) (lf 532535) (lf 532535)) (node (lf 696403) (lf 950352990869733412) (lf 696403) (lf 696403)) (node (lf 13724904574675183108148) (lf 801737501701455908) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 125905692598437) (lf 100059853537315) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823350956091) (lf 7527091329569755938856) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007709) (lf 1062965524495695952) (lf 1007709) (lf 1007709)) (node (lf 140204578824383) (lf 8707800044979138199594) (lf 140204578824383) (lf 140204578824383)))))) (node (node (node (node (node (lf 90117) (lf 3162371) (lf 846774598292176946) (lf 90117)) (node (lf 6641602578041397330052) (lf 927848737836482614) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523358271) (lf 7822257249148155150376) (lf 8523358271) (lf 8523358271)) (node (lf 1007643) (lf 1099008065611399276) (lf 1007643) (lf 1007643))) (node (node (lf 4899151881) (lf 3227955) (lf 8781695128555888640080) (lf 4899151881)) (node (lf 59927477723173) (lf 7822131139562495524888) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646665) (lf 8265042163909842763828) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 6936642381429482881036) (lf 1990891) (lf 1990891))) (node (node (lf 149534520999944) (lf 3539297) (lf 149534520999944) (lf 149534520999944)) (node (lf 8929061900174174208146) (lf 900812289282998300) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 130306960662733) (lf 1144027563506122816) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726091) (lf 936845489046421518) (lf 15906726091) (lf 15906726091))) (node (node (lf 972861642219094152) (lf 107214866432028) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3557105689) (lf 7379454321087469649950) (lf 3557105689) (lf 3557105689)) (node (lf 1744981) (lf 950362886474530852) (lf 1744981) (lf 1744981)) (node (lf 16443547829) (lf 1044931881579905060) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1335435) (lf 3178765) (lf 1071961176730878014) (lf 1335435)) (node (lf 1384489) (lf 1144021520219095098) (lf 1384489) (lf 1384489)) (node (lf 105015844192414) (lf 8264952087519248678956) (lf 105015844192414) (lf 105015844192414)) (node (lf 9224371956932425629850) (lf 7674512142180183867400) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1006739467) (lf 3440961) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577765) (lf 810731500105793560) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035269) (lf 9371783759039157452854) (lf 128107132035269) (lf 128107132035269)) (node (lf 6778560549) (lf 8560054939110678544396) (lf 6778560549) (lf 6778560549))) (node (node (lf 46731190542357) (lf 3441009) (lf 46731190542357) (lf 46731190542357)) (node (lf 7852171301) (lf 819754091852234780) (lf 7852171301) (lf 7852171301)) (node (lf 100949364644900102929432590) (lf 1004379691844468744) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676909) (lf 8707908115977032499214) (lf 15906676909) (lf 15906676909))) (node (node (lf 51131384569869) (lf 139651063988252) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 7379508364282998194206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8117540287063797563540) (lf 950367284923760682) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144050111280365750) (lf 7674701308757696561188) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 9463472261) (lf 3440925) (lf 7674692309255023198258) (lf 9463472261)) (node (lf 128104447402121) (lf 918844288233209928) (lf 128104447402121) (lf 128104447402121)) (node (lf 55531042054213) (lf 918828887084367916) (lf 55531042054213) (lf 55531042054213)) (node (lf 1040479) (lf 7010528434717234380808) (lf 1040479) (lf 1040479))) (node (node (lf 3020136461) (lf 3162443) (lf 3020136461) (lf 3020136461)) (node (lf 7449600043) (lf 7822257240352062128152) (lf 7449600043) (lf 7449600043)) (node (lf 5167996939) (lf 8265096208204882935862) (lf 5167996939) (lf 5167996939)) (node (lf 16040927463) (lf 7674701295563557027852) (lf 16040927463) (lf 16040927463))) (node (node (lf 954846693886673028) (lf 3416479) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 846776247694688404) (lf 1144014369366392860) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 5436465229) (lf 950352989259120652) (lf 5436465229) (lf 5436465229)) (node (lf 139654017663206) (lf 1071953478270435348) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 12819095703) (lf 92369916002344) (lf 12819095703) (lf 12819095703)) (node (lf 9224218816401005428890) (lf 7822257243650597011486) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777815) (lf 127558315540584) (lf 1777815) (lf 1777815)) (node (lf 16846315707) (lf 1071953479478394918) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4764852231) (lf 3211559) (lf 8707746011679214305340) (lf 4764852231)) (node (lf 129205167038635) (lf 774702701744455704) (lf 129205167038635) (lf 129205167038635)) (node (lf 8412670170696942895236) (lf 7600878312461798129716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843877) (lf 8707709954294892953608) (lf 843877) (lf 843877))) (node (node (lf 5301854223) (lf 3539285) (lf 5301854223) (lf 5301854223)) (node (lf 32439284441139) (lf 774706000279355420) (lf 32439284441139) (lf 32439284441139)) (node (lf 59928820162573) (lf 9371864826031473524794) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047028777) (lf 792723703900438542) (lf 7047028777) (lf 7047028777))) (node (node (lf 10671546515) (lf 878304192119652376) (lf 10671546515) (lf 10671546515)) (node (lf 855784546461073558) (lf 954873077803057180) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794705) (lf 950350790772703252) (lf 794705) (lf 794705)) (node (lf 8255332403) (lf 8781695095570539806740) (lf 8255332403) (lf 8255332403))) (node (node (lf 1368227) (lf 98960543318068) (lf 1368227) (lf 1368227)) (node (lf 11658617006051033448476) (lf 6715389554328785485864) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 794713) (lf 1062965523153518652) (lf 794713) (lf 794713)) (node (lf 14093884496544902398014) (lf 1062946280492073002) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 155659) (lf 3227907) (lf 1071954579661111346) (lf 155659)) (node (lf 8412526040113556504708) (lf 1144021519950659638) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216705591) (lf 927833887450071080) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810635) (lf 7674476113383164837896) (lf 1810635) (lf 1810635))) (node (node (lf 110511187370119) (lf 3178809) (lf 9003083092232709718120) (lf 110511187370119)) (node (lf 11068532865973856059404) (lf 6715371531134182948888) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259970569) (lf 9371864822732938641460) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 6567779557548658819084) (lf 1990819) (lf 1990819))) (node (node (lf 1204243) (lf 3309923) (lf 1204243) (lf 1204243)) (node (lf 3557187621) (lf 1008898681950502940) (lf 3557187621) (lf 3557187621)) (node (lf 130305886822541) (lf 7600977402648716738632) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 1098975075632054286) (lf 16040943787) (lf 16040943787))) (node (node (lf 1946378251) (lf 13086752796) (lf 1946378251) (lf 1946378251)) (node (lf 532521) (lf 9371702681051725103134) (lf 532521) (lf 532521)) (node (lf 102762974726248130400632900) (lf 1099000915631702052) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 6936777502612443775012) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7158066364012550996100) (lf 3408145) (lf 1071964475265761348) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 109964249595968) (lf 2751782921) (lf 2751782921)) (node (lf 139650796011678) (lf 7379517379178834346028) (lf 139650796011678) (lf 139650796011678)) (node (lf 6510321693) (lf 6567779555349635563528) (lf 6510321693) (lf 6510321693))) (node (node (lf 10403029131) (lf 3547567) (lf 10403029131) (lf 10403029131)) (node (lf 103915460010125) (lf 9371756720948718764056) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595131529) (lf 954863182198341686) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 846773496364630028) (lf 15638241445) (lf 15638241445))) (node (node (lf 83417800140907063963435012) (lf 3539313) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64325524299797) (lf 918833285130780700) (lf 64325524299797) (lf 64325524299797)) (node (lf 131405666967695) (lf 122607358771208) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 6567779561946705330196) (lf 1957999) (lf 1957999))) (node (node (lf 10478164998020038606860) (lf 878301993499017246) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 103916399648939) (lf 9371756724247253647390) (lf 103916399648939) (lf 103916399648939)) (node (lf 974937) (lf 1071972721200316458) (lf 974937) (lf 974937)) (node (lf 8523833459) (lf 8707800041680603316260) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 10000375941) (lf 3408159) (lf 8560145031993947045938) (lf 10000375941)) (node (lf 128104984289417) (lf 1144024269602144328) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681115943859833552900) (lf 1144008871808335916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2089183) (lf 882802293115224072) (lf 2089183) (lf 2089183))) (node (node (lf 81000834017453136196747268) (lf 3490125) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7449403407) (lf 927825091357048856) (lf 7449403407) (lf 7449403407)) (node (lf 15772262603) (lf 918836583665762362) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 7674728317161321299980) (lf 16577847527) (lf 16577847527))) (node (node (lf 954862087250813060) (lf 3441023) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857884217955877012) (lf 927843783054671900) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223439) (lf 950362884863918092) (lf 6510223439) (lf 6510223439)) (node (lf 1144045712696983758) (lf 7674647256766074994708) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 8191210140077751713934) (lf 94562295316515) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222026797) (lf 927828389891932190) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827015) (lf 130856850423918) (lf 1827015) (lf 1827015)) (node (lf 2056381) (lf 8781505954281794551846) (lf 2056381) (lf 2056381)))) (node (node (node (lf 13355786375) (lf 3244331) (lf 9002947960054632546364) (lf 13355786375)) (node (lf 1053944578930204834) (lf 83567178907672) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6912811079) (lf 837768491032854580) (lf 6912811079) (lf 6912811079)) (node (lf 942187) (lf 8707800026287440527368) (lf 942187) (lf 942187))) (node (node (lf 113810124955787) (lf 3490135) (lf 113810124955787) (lf 113810124955787)) (node (lf 92487031319405306755432466) (lf 86865713807388) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100344237589254090412032012) (lf 9371900854828492554298) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108541542568) (lf 792724803412082702) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12282159239) (lf 1008913529116033048) (lf 12282159239) (lf 12282159239)) (node (lf 1107989974220062870) (lf 954875276826345500) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709085556937) (lf 950362885400789012) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577880243) (lf 9002758795676143108132) (lf 16577880243) (lf 16577880243))) (node (node (lf 88253503491431971867082756) (lf 1008913530995081268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685107373) (lf 8264916056523206393896) (lf 12685107373) (lf 12685107373)) (node (lf 15101272277) (lf 1044951124778221630) (lf 15101272277) (lf 15101272277)) (node (lf 17114816759) (lf 7674692304856976687146) (lf 17114816759) (lf 17114816759))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 936852088397889596) (lf 1204357)) (node (lf 100616656707719) (lf 107214866481210) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228309023) (lf 7822338313941447966760) (lf 4228309023) (lf 4228309023)) (node (lf 2056415) (lf 6124958618387998687240) (lf 2056415) (lf 2056415))) (node (node (lf 110512261111941) (lf 3391803) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304007577771) (lf 9371702677753190219800) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485861384) (lf 9371900851529957670964) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315726437) (lf 9002749775282748817420) (lf 7315726437) (lf 7315726437))) (node (node (lf 12013707411) (lf 3195245) (lf 12013707411) (lf 12013707411)) (node (lf 33538661834773) (lf 837764092583575580) (lf 33538661834773) (lf 33538661834773)) (node (lf 8707800064226900869260) (lf 8265096220299510841420) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 8707709957593427836942) (lf 1941613) (lf 1941613))) (node (node (lf 10671579283) (lf 112163272884252) (lf 10671579283) (lf 10671579283)) (node (lf 1531963) (lf 774706001621647390) (lf 1531963) (lf 1531963)) (node (lf 102762974726246480931749908) (lf 950362886608748582) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800691) (lf 8707664933691781955620) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 2483101701) (lf 3522833) (lf 1098992670099800144) (lf 2483101701)) (node (lf 7046766629) (lf 113260637044800) (lf 7046766629) (lf 7046766629)) (node (lf 565315) (lf 8264961094718503436332) (lf 565315) (lf 565315)) (node (lf 15101305045) (lf 6272640657369000624136) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476787339) (lf 3293509) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 7527091320773662916632) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7969930299079227113608) (lf 8265042165009354391606) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 1044931879969292300) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516071190675) (lf 3408249) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460787) (lf 1144013269854748700) (lf 134702859460787) (lf 134702859460787)) (node (lf 8781650092566125297862) (lf 950367282642059272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1040495) (lf 9002749779680795328532) (lf 1040495) (lf 1040495))) (node (node (lf 10551960965571011592206) (lf 900809546275553310) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105015911276699) (lf 7527091324072197799966) (lf 105015911276699) (lf 105015911276699)) (node (lf 974919) (lf 122608164405308) (lf 974919) (lf 974919)) (node (lf 8255266875) (lf 8781713118765142343716) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13221666949) (lf 3522847) (lf 9003074055346641010738) (lf 13221666949)) (node (lf 1044928033423917192) (lf 954876383787122766) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 125908377215173) (lf 7600977387255553949740) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348696) (lf 1071953477465128968) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112159649513604) (lf 3440975) (lf 112159649513604) (lf 112159649513604)) (node (lf 1360147563424301070) (lf 7527172385566955733016) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 15772246155) (lf 1144016568389730362) (lf 15772246155) (lf 15772246155)) (node (lf 15503777959) (lf 8781587004781436207116) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080563219) (lf 113262784528419) (lf 2080563219) (lf 2080563219)) (node (lf 3691405351) (lf 109955995140124) (lf 3691405351) (lf 3691405351)) (node (lf 5436448841) (lf 1062965519932293132) (lf 5436448841) (lf 5436448841)) (node (lf 7315726417) (lf 8707709960891962720276) (lf 7315726417) (lf 7315726417))) (node (node (lf 15033680024) (lf 918828892922937388) (lf 15033680024) (lf 15033680024)) (node (lf 33539064438813) (lf 7822320294045380313118) (lf 33539064438813) (lf 33539064438813)) (node (lf 2023575) (lf 950367285460631602) (lf 2023575) (lf 2023575)) (node (lf 2007229) (lf 8781695105466144456742) (lf 2007229) (lf 2007229)))) (node (node (node (lf 11208417415) (lf 3457325) (lf 9003074060844199149628) (lf 11208417415)) (node (lf 1417261) (lf 954846689523630104) (lf 1417261) (lf 1417261)) (node (lf 98531217785703672605851654) (lf 9371783757939645825076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 8781713103371979554824) (lf 1925349) (lf 1925349))) (node (node (lf 113259295359110) (lf 3539291) (lf 113259295359110) (lf 113259295359110)) (node (lf 102816485367955) (lf 954849988058529820) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912724082885) (lf 1008916274136809536) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 8781397854696597929998) (lf 1925227) (lf 1925227))) (node (node (lf 1677893641) (lf 92369915805724) (lf 1677893641) (lf 1677893641)) (node (lf 450613) (lf 1008919572671741980) (lf 450613) (lf 450613)) (node (lf 123159329751240) (lf 1062965520469164052) (lf 123159329751240) (lf 123159329751240)) (node (lf 7852679253) (lf 7674611236765148987428) (lf 7852679253) (lf 7852679253))) (node (node (lf 88255274414894044026257412) (lf 837769597188259894) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738356244535) (lf 9371756729744811786280) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272217) (lf 1062965523690389572) (lf 15101272217) (lf 15101272217)) (node (lf 17114783935) (lf 8560145027595900534826) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 1098981674983522364) (lf 1204359)) (node (lf 819747502366670982) (lf 954865386523361338) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 105015911309471) (lf 6715425585324827770924) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728667) (lf 8559928836122088685576) (lf 1728667) (lf 1728667))) (node (node (lf 900812293645844612) (lf 3277117) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103915460059277) (lf 774702703086764056) (lf 103915460059277) (lf 103915460059277)) (node (lf 128107132035271) (lf 7527109351664846848054) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 8781397853597086302220) (lf 7315693637) (lf 7315693637))) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074917) (lf 927836086473162780) (lf 4094074917) (lf 4094074917)) (node (lf 1695823) (lf 9371900865823608832078) (lf 1695823) (lf 1695823)) (node (lf 15906726093) (lf 8781505941087655018510) (lf 15906726093) (lf 15906726093))) (node (node (lf 12550627467) (lf 116561319460892) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487979) (lf 9371720695450234617886) (lf 33539064487979) (lf 33539064487979)) (node (lf 134705007206597) (lf 122607359049770) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880247) (lf 7674692301558441803812) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630618117) (lf 3408153) (lf 1071986465498316908) (lf 4630618117)) (node (lf 92919941079177) (lf 123156241842240) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 7822257251347178405932) (lf 1630403) (lf 1630403)) (node (lf 1810645) (lf 8560036922513145774088) (lf 1810645) (lf 1810645))) (node (node (lf 7453250302387237781643) (lf 3408201) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228210727) (lf 837753097870065688) (lf 4228210727) (lf 4228210727)) (node (lf 8560262142083443753096) (lf 9371864823832450269238) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449944167) (lf 9002812825677532119052) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108257235077) (lf 3506553) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915996881045) (lf 918834384642424860) (lf 103915996881045) (lf 103915996881045)) (node (lf 8781650092016033906830) (lf 1004417075240370184) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735119) (lf 846773496901500948) (lf 8523735119) (lf 8523735119))) (node (node (lf 10671579287) (lf 954870333990141982) (lf 10671579287) (lf 10671579287)) (node (lf 7010609527555859234970) (lf 837756396404949022) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777875) (lf 122608701276228) (lf 1777875) (lf 1777875)) (node (lf 2056379) (lf 846773498109460518) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1006706695) (lf 3260709) (lf 8707718990081450033212) (lf 1006706695)) (node (lf 3959791659) (lf 1144030864524427348) (lf 3959791659) (lf 3959791659)) (node (lf 125907840311429) (lf 6863008549512073887796) (lf 125907840311429) (lf 125907840311429)) (node (lf 1843421) (lf 7010609499510527197192) (lf 1843421) (lf 1843421))) (node (node (lf 1171471) (lf 3375445) (lf 1171471) (lf 1171471)) (node (lf 1450156) (lf 9371873814539030609944) (lf 1450156) (lf 1450156)) (node (lf 42336231399437) (lf 8265042167208377647162) (lf 42336231399437) (lf 42336231399437)) (node (lf 860261) (lf 8781713105571002810380) (lf 860261) (lf 860261))) (node (node (lf 10268893331) (lf 878300893584719896) (lf 10268893331) (lf 10268893331)) (node (lf 105015642841239) (lf 123151745286172) (lf 105015642841239) (lf 105015642841239)) (node (lf 663629) (lf 116010289053710) (lf 663629) (lf 663629)) (node (lf 202317522337872) (lf 8781532965983954173972) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 319523) (lf 819754099167117364) (lf 319523) (lf 319523)) (node (lf 33538661785629) (lf 9371873817837565493278) (lf 33538661785629) (lf 33538661785629)) (node (lf 5973385289) (lf 1099000916571226162) (lf 5973385289) (lf 5973385289)) (node (lf 16443613373) (lf 855780697632653354) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 1677795335) (lf 3457327) (lf 8707908142365311565886) (lf 1677795335)) (node (lf 33538124898317) (lf 6641539518842936737816) (lf 33538124898317) (lf 33538124898317)) (node (lf 15503843527) (lf 954862082686713908) (lf 15503843527) (lf 15503843527)) (node (lf 1925351) (lf 8559928838321111941132) (lf 1925351) (lf 1925351))) (node (node (lf 1006739465) (lf 3440993) (lf 1006739465) (lf 1006739465)) (node (lf 133602945163411) (lf 810740295393411100) (lf 133602945163411) (lf 133602945163411)) (node (lf 112713566560397) (lf 1008918473160097856) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742763) (lf 8707628892800135020558) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268893321) (lf 107214463729692) (lf 10268893321) (lf 10268893321)) (node (lf 3691323417) (lf 6346436652957855711262) (lf 3691323417) (lf 3691323417)) (node (lf 1745107) (lf 116010289233956) (lf 1745107) (lf 1745107)) (node (lf 16443662549) (lf 846773497975242788) (lf 16443662549) (lf 16443662549))) (node (node (lf 99517145063557) (lf 100066497396790) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592311) (lf 7822239234749645635624) (lf 4362592311) (lf 4362592311)) (node (lf 761883) (lf 1071972723750453328) (lf 761883) (lf 761883)) (node (lf 140204310388927) (lf 8781587021274110623786) (lf 140204310388927) (lf 140204310388927)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 936846590839750706) (lf 155653)) (node (lf 8412526040113757855906) (lf 1008906383028650038) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 69823350956063) (lf 8264979106917989695528) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825608356753915930) (lf 6124949611188743929864) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 4899282953) (lf 3277107) (lf 9003056057440805912656) (lf 4899282953)) (node (lf 59926403915789) (lf 9371657641756916432920) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 9371846808334429126708) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925315) (lf 7674512144379207122956) (lf 1925315) (lf 1925315))) (node (node (lf 149538950201356) (lf 3162467) (lf 149538950201356) (lf 149538950201356)) (node (lf 8929061901273685835922) (lf 918826688060915740) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510062301325) (lf 1008922871206674496) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726059) (lf 1044931880103510030) (lf 15906726059) (lf 15906726059))) (node (node (lf 1269787) (lf 4295254044) (lf 1269787) (lf 1269787)) (node (lf 434217) (lf 7527028273677414498334) (lf 434217) (lf 434217)) (node (lf 48933972254741) (lf 950363985986175012) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443416757) (lf 1062946280089419812) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597579) (lf 3244301) (lf 1098982774495150142) (lf 1597579)) (node (lf 2751782949) (lf 109955995140131) (lf 2751782949) (lf 2751782949)) (node (lf 139650796044470) (lf 9371756731943835041836) (lf 139650796044470) (lf 139650796044470)) (node (lf 1810525) (lf 8781316786604770230280) (lf 1810525) (lf 1810525))) (node (node (lf 2885787659) (lf 3473729) (lf 2885787659) (lf 2885787659)) (node (lf 103915728511117) (lf 7379508360984463310872) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455598217) (lf 900819985864589366) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906709733) (lf 8707628891700623392780) (lf 15906709733) (lf 15906709733))) (node (node (lf 46732801155093) (lf 3457393) (lf 46732801155093) (lf 46732801155093)) (node (lf 7852171285) (lf 837768490630152220) (lf 7852171285) (lf 7852171285)) (node (lf 100949364644899552838074382) (lf 950340894362599432) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307497500845) (lf 8781695092272004923406) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10478020865789331144716) (lf 810737553727979550) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178124558541550600218) (lf 7527082316872943042590) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003002018649834406036) (lf 950373881993625642) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 958569) (lf 8560145024297365651492) (lf 958569) (lf 958569)))) (node (node (node (lf 10000343173) (lf 3473693) (lf 8707709977384637136946) (lf 10000343173)) (node (lf 97318121808009) (lf 927851487487967304) (lf 97318121808009) (lf 97318121808009)) (node (lf 46734412128261) (lf 927836086473326636) (lf 46734412128261) (lf 46734412128261)) (node (lf 778271) (lf 7674611221371986198536) (lf 778271) (lf 778271))) (node (node (lf 5167620109) (lf 3342667) (lf 5167620109) (lf 5167620109)) (node (lf 7449436175) (lf 9371783742546483036184) (lf 7449436175) (lf 7449436175)) (node (lf 7181295691) (lf 9371900852629469298742) (lf 7181295691) (lf 7181295691)) (node (lf 16577798375) (lf 8560145011103226118156) (lf 16577798375) (lf 16577798375))) (node (node (lf 954862087250813074) (lf 3359103) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1098981675319574692) (lf 102258876825628) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53331750412361) (lf 116010289037324) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407344877774) (lf 1098975076034707476) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12819095695) (lf 107213658521640) (lf 12819095695) (lf 12819095695)) (node (lf 9224227823600260169882) (lf 9371783745845017919518) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728711) (lf 129756533489772) (lf 1728711) (lf 1728711)) (node (lf 16846250171) (lf 7674692302657953431590) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9597689991) (lf 3227943) (lf 8560226102284798001212) (lf 9597689991)) (node (lf 129204227498123) (lf 810731499300290584) (lf 129204227498123) (lf 129204227498123)) (node (lf 8412670172895966150788) (lf 7822239241346715402292) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942181) (lf 7674701293364533772296) (lf 942181) (lf 942181))) (node (node (lf 647183) (lf 3359063) (lf 647183) (lf 647183)) (node (lf 92484965266054652776169490) (lf 810734797835190300) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 59928551661581) (lf 8265069188806141919290) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108608430249) (lf 6567779558648170446862) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12282159251) (lf 89620398735384) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161190) (lf 1008916274136809500) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 114912858317001) (lf 950352989795991572) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577896691) (lf 792724804888477732) (lf 16577896691) (lf 16577896691))) (node (node (lf 1400995) (lf 107214463828020) (lf 1400995) (lf 1400995)) (node (lf 11658630518499183001628) (lf 6862963506918730334248) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 729161) (lf 1062972120223285308) (lf 729161) (lf 729161)) (node (lf 14093884496544365527102) (lf 1071953479746830378) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 1098976177425383474) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 102258876825635) (lf 1368103) (lf 1368103)) (node (lf 4228341791) (lf 954855485616947240) (lf 4228341791) (lf 4228341791)) (node (lf 2056413) (lf 8559919828922833928200) (lf 2056413) (lf 2056413))) (node (node (lf 110512261111943) (lf 3211577) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318390292645) (lf 6862945483724127797272) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874249) (lf 8265069185507607035956) (lf 57729796874249) (lf 57729796874249)) (node (lf 1597603) (lf 6936714439023520940044) (lf 1597603) (lf 1597603))) (node (node (lf 3422724115) (lf 3342691) (lf 3422724115) (lf 3422724115)) (node (lf 3557187605) (lf 1144006672784883740) (lf 3557187605) (lf 3557187605)) (node (lf 130306960629901) (lf 8265060189303468556360) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846250155) (lf 6936777490517815869454) (lf 16846250155) (lf 16846250155))) (node (node (lf 3959660571) (lf 109962102112284) (lf 3959660571) (lf 3959660571)) (node (lf 532505) (lf 6641602572536254922782) (lf 532505) (lf 532505)) (node (lf 102762089264516544363790356) (lf 950352991003951142) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1040503) (lf 7010564478907416199204) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1089541) (lf 3440913) (lf 1044949474571255888) (lf 1089541)) (node (lf 7046766631) (lf 112155286831139) (lf 7046766631) (lf 7046766631)) (node (lf 4362592317) (lf 7527091331768779194412) (lf 4362592317) (lf 4362592317)) (node (lf 6241820749) (lf 7674584199774221926408) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476770955) (lf 3178821) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 6863008534118911098904) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668971721) (lf 1008906378532094006) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443613413) (lf 855780695619387404) (lf 16443613413) (lf 16443613413))) (node (node (lf 83418980840614172431630340) (lf 3277173) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 927840484519739420) (lf 64324987297813) (lf 64324987297813)) (node (lf 113813078204559) (lf 950357387037261832) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449960527) (lf 6936714443421567451156) (lf 7449960527) (lf 7449960527))) (node (node (lf 85837127663780156267462668) (lf 878304192522305566) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399648923) (lf 6863008537417445982238) (lf 103916399648923) (lf 103916399648923)) (node (lf 729111) (lf 1098994318964588586) (lf 729111) (lf 729111)) (node (lf 8523833451) (lf 8781587017975575740452) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 11074117765) (lf 3440927) (lf 9002866889763781591090) (lf 11074117765)) (node (lf 792726454291169416) (lf 927853686511222860) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 117111747322053) (lf 7600959372857044434988) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826975) (lf 936845488643768328) (lf 1826975) (lf 1826975))) (node (node (lf 112711552835723) (lf 3539277) (lf 112711552835723) (lf 112711552835723)) (node (lf 7449600015) (lf 954846689523925016) (lf 7449600015) (lf 7449600015)) (node (lf 13758980235) (lf 927843783054721082) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 8707745985290935238668) (lf 16040911047) (lf 16040911047))) (node (node (lf 1237015) (lf 3473791) (lf 1237015) (lf 1237015)) (node (lf 1098981675319459988) (lf 954865381221548060) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510223439) (lf 950367282910494732) (lf 6510223439) (lf 6510223439)) (node (lf 7449976937) (lf 9002812830075578630164) (lf 7449976937) (lf 7449976937))) (node (node (lf 15100797081) (lf 94568939257900) (lf 15100797081) (lf 15100797081)) (node (lf 35738222026781) (lf 954849988058808350) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826967) (lf 134154580000884) (lf 1826967) (lf 1826967)) (node (lf 16846332141) (lf 8560226090190170095654) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 10134610055) (lf 3260715) (lf 8707908141265799938108) (lf 10134610055)) (node (lf 1053936882281627786) (lf 900803493189877784) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 4899528711) (lf 7379535397975390371892) (lf 4899528711) (lf 4899528711)) (node (lf 942147) (lf 8781587002582412951560) (lf 942147) (lf 942147))) (node (node (lf 113810124955783) (lf 3359067) (lf 113810124955783) (lf 113810124955783)) (node (lf 102816619602099) (lf 900806791724777500) (lf 102816619602099) (lf 102816619602099)) (node (lf 100344827885064449117683724) (lf 918844280247222336) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1049465172316979368) (lf 7674593210272011567118) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6715326495144419672198) (lf 1144021517937393688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 1008918473160097820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008921229322191048) (lf 950367283447365652) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16846315699) (lf 792727003911766052) (lf 16846315699) (lf 16846315699))) (node (node (lf 88255274414894044227608610) (lf 1144013272338382900) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12685058221) (lf 9371720700947792756776) (lf 12685058221) (lf 12685058221)) (node (lf 14564368585) (lf 1062965523287736382) (lf 14564368585) (lf 14564368585)) (node (lf 17114816751) (lf 8560136020396645777450) (lf 17114816751) (lf 17114816751))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1044938479454978108) (lf 1335429)) (node (lf 127005875314855) (lf 900827140340645946) (lf 127005875314855) (lf 127005875314855)) (node (lf 8523341879) (lf 9371864816135868874792) (lf 8523341879) (lf 8523341879)) (node (lf 1826971) (lf 6272532570977943535624) (lf 1826971) (lf 1826971))) (node (node (lf 110512261243017) (lf 3506491) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915460059301) (lf 6641602569237720039448) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912455614661) (lf 9371954894725486215220) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258181) (lf 792724803277864972) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403111059) (lf 3244397) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 94562295316508) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898132620) (lf 9371900864724097204300) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742797) (lf 8781496933888400261134) (lf 7315742797) (lf 7315742797))) (node (node (lf 10671579275) (lf 113260637044764) (lf 10671579275) (lf 10671579275)) (node (lf 34638710399027) (lf 7379472335485979164702) (lf 34638710399027) (lf 34638710399027)) (node (lf 134704738771141) (lf 950367284655325222) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800679) (lf 8781451909986754379812) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 4630585349) (lf 3178773) (lf 1062977067220303976) (lf 4630585349)) (node (lf 57727112224777) (lf 113262784528448) (lf 57727112224777) (lf 57727112224777)) (node (lf 581699) (lf 9371765739143089799212) (lf 581699) (lf 581699)) (node (lf 15101305037) (lf 792724803009429512) (lf 15101305037) (lf 15101305037))) (node (node (lf 13624270987) (lf 3342661) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 7600878297068635340824) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560226109437932765320) (lf 7600977392753112088630) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 1062946278478807052) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108257235091) (lf 3424633) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517816152213) (lf 837769590141796380) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191291231262545068174) (lf 936823494854443016) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 909391) (lf 8781397857995132813332) (lf 909391) (lf 909391))) (node (node (lf 10551960982613777399830) (lf 900827138461597726) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911211163) (lf 7600878300367170224158) (lf 105015911211163) (lf 105015911211163)) (node (lf 581655) (lf 116011228856382) (lf 581655) (lf 581655)) (node (lf 2089211) (lf 9003074047650059616292) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 9003083062545895768114) (lf 13221798021)) (node (lf 1044931881915957384) (lf 1008919579315667022) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 117111478853765) (lf 9371864818334892130348) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348688) (lf 7674647250169005228040) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112161729912970) (lf 3457359) (lf 112161729912970) (lf 112161729912970)) (node (lf 1360147564766511118) (lf 9371846792941266337816) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 8634004080183119200394) (lf 7527172404258653405242) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266164902) (lf 9002947933666353479692) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080563207) (lf 107212584484888) (lf 2080563207) (lf 2080563207)) (node (lf 7986405427) (lf 112155286831132) (lf 7986405427) (lf 7986405427)) (node (lf 5436448841) (lf 1071933684510777356) (lf 5436448841) (lf 5436448841)) (node (lf 1657385143260479568) (lf 8781496937186935144468) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1835166) (lf 927848737165393964) (lf 1835166) (lf 1835166)) (node (lf 35738221977645) (lf 7822338308443889827870) (lf 35738221977645) (lf 35738221977645)) (node (lf 9076798002143725928598) (lf 1044951123972915250) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1941725) (lf 8781713119864653971494) (lf 1941725) (lf 1941725)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 8560226103384309628990) (lf 13356032135)) (node (lf 33538124898341) (lf 1008889885857382424) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893181639) (lf 900818886352961588) (lf 13893181639) (lf 13893181639)) (node (lf 1990885) (lf 6124958620587021942796) (lf 1990885) (lf 1990885))) (node (node (lf 113260302033034) (lf 3318163) (lf 113260302033034) (lf 113260302033034)) (node (lf 133603213615283) (lf 1008893184392282140) (lf 133603213615283) (lf 133603213615283)) (node (lf 130306155323595) (lf 1144024264971190336) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976939) (lf 792727002435371022) (lf 7449976939) (lf 7449976939))) (node (node (lf 10330573011789929414664) (lf 107213658325020) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362526761) (lf 1144027563506122780) (lf 4362526761) (lf 4362526761)) (node (lf 123159329734856) (lf 1071972719723921428) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852564565) (lf 8707628904894762926116) (lf 7852564565) (lf 7852564565))) (node (node (lf 99517413531813) (lf 837769590745808950) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592315) (lf 6863008542915004121128) (lf 4362592315) (lf 4362592315)) (node (lf 14564270233) (lf 1098994320709419076) (lf 14564270233) (lf 14564270233)) (node (lf 17114718399) (lf 8781505956480817807402) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 936853187909517374) (lf 1335431)) (node (lf 1035927981128999074) (lf 954865381221621818) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 140200551866551) (lf 810742495222071340) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056395) (lf 8707502788712033533960) (lf 2056395) (lf 2056395))) (node (node (lf 900812294652502150) (lf 3350935) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130303739125901) (lf 9371720692151699734552) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614601) (lf 7600896327959819272246) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 792727002301153292) (lf 7315693605) (lf 7315693605))) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 4094074901) (lf 954857684640038940) (lf 4094074901) (lf 4094074901)) (node (lf 100949364644900102929465414) (lf 9371954912317672259668) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726061) (lf 8560226076996030562318) (lf 15906726061) (lf 15906726061))) (node (node (lf 837756402512576650) (lf 123156241842204) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33539064422427) (lf 6715425577628246376478) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510330671253) (lf 950357389318963242) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783975) (lf 8707709969688055742500) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2483200005) (lf 3424537) (lf 1099008063262589036) (lf 2483200005)) (node (lf 128104447402149) (lf 123158389325888) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 8264979109117012951084) (lf 1663171) (lf 1663171)) (node (lf 1810637) (lf 8707610875103090622472) (lf 1810637) (lf 1810637))) (node (node (lf 1155085) (lf 3424585) (lf 1155085) (lf 1155085)) (node (lf 2886000655) (lf 7379535382582227583000) (lf 2886000655) (lf 2886000655)) (node (lf 1663051) (lf 7822347328837284118582) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 7674692288364302270476) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136316053) (lf 3539321) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460773) (lf 927841584031383580) (lf 134702859460773) (lf 134702859460773)) (node (lf 1712209) (lf 1062965519663857672) (lf 1712209) (lf 1712209)) (node (lf 140203773485263) (lf 936845489449074708) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671579279) (lf 1144003926154002462) (lf 10671579279) (lf 10671579279)) (node (lf 9224227824150620029098) (lf 7379535385880762466334) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827033) (lf 116012436815952) (lf 1827033) (lf 1827033)) (node (lf 17114816755) (lf 936845490657034278) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 8781505966376422457404) (lf 2617319431)) (node (lf 7181131819) (lf 1144030866671910996) (lf 7181131819) (lf 7181131819)) (node (lf 8412670172896167502018) (lf 819754092523339828) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101272273) (lf 7231970428395444469768) (lf 15101272273) (lf 15101272273))) (node (node (lf 122891) (lf 3391829) (lf 122891) (lf 122891)) (node (lf 1450152) (lf 8265096191712208519192) (lf 1450152) (lf 1450152)) (node (lf 59928551710733) (lf 9371846811632964010042) (lf 59928551710733) (lf 59928551710733)) (node (lf 860233) (lf 9003074034455920082956) (lf 860233) (lf 860233))) (node (node (lf 10671562903) (lf 819744752580083736) (lf 10671562903) (lf 10671562903)) (node (lf 135802505322675) (lf 139646432968732) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510223433) (lf 122607358820366) (lf 6510223433) (lf 6510223433)) (node (lf 202317388120144) (lf 8560226080294565445652) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 352291) (lf 878301994975412276) (lf 352291) (lf 352291)) (node (lf 95507501207548606221221916) (lf 8265096195010743402526) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 729173) (lf 950363987596787772) (lf 729173) (lf 729173)) (node (lf 1126034063100707004) (lf 882802295396925482) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 4899020807) (lf 3506479) (lf 8781713133058793504830) (lf 4899020807)) (node (lf 59927477723179) (lf 6715326495137909162008) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893165191) (lf 1008905279020466228) (lf 13893165191) (lf 13893165191)) (node (lf 1990887) (lf 8707502790911056789516) (lf 1990887) (lf 1990887))) (node (node (lf 5435940877) (lf 3473761) (lf 5435940877) (lf 5435940877)) (node (lf 6863008549520194945170) (lf 819747494782369820) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 130305886871693) (lf 1144026463994478656) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960491) (lf 8781415869095107444750) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268876937) (lf 100066497314844) (lf 10268876937) (lf 10268876937)) (node (lf 450601) (lf 6641584558137745408030) (lf 450601) (lf 450601)) (node (lf 1728707) (lf 122607359000612) (lf 1728707) (lf 1728707)) (node (lf 16443662517) (lf 855780697230000164) (lf 16443662517) (lf 16443662517))) (node (node (lf 125906229469349) (lf 107214598045750) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356211743) (lf 8264961092519480180776) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007699) (lf 1098994321514725456) (lf 1007699) (lf 1007699)) (node (lf 9408965512754617893054) (lf 8707908131370195288106) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 90119) (lf 3195139) (lf 1044932981896839218) (lf 90119)) (node (lf 8412490009117514285188) (lf 1008913531129298998) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228341815) (lf 900812289283194920) (lf 4228341815) (lf 4228341815)) (node (lf 1827037) (lf 6272523563778688778248) (lf 1827037) (lf 1827037))) (node (node (lf 79791760605869319544422404) (lf 3309875) (lf 8781713142954398154832) (lf 79791760605869319544422404)) (node (lf 59927477723149) (lf 6346436649659320827928) (lf 59927477723149) (lf 59927477723149)) (node (lf 57729796874309) (lf 7822338320538517733428) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 6272631652368769122316) (lf 1925283) (lf 1925283))) (node (node (lf 149538950201352) (lf 3228003) (lf 149538950201352) (lf 149538950201352)) (node (lf 1482805) (lf 927833887449874460) (lf 1482805) (lf 1482805)) (node (lf 130306155323533) (lf 1144030862041055296) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846282987) (lf 1062946278613024782) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080612379) (lf 10939269148) (lf 2080612379) (lf 2080612379)) (node (lf 434201) (lf 7600815249972386922526) (lf 434201) (lf 434201)) (node (lf 51132995510293) (lf 1044951123033391140) (lf 51132995510293) (lf 51132995510293)) (node (lf 134705544077493) (lf 1071953479344177188) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1335443) (lf 3293453) (lf 1044942877501489220) (lf 1335443)) (node (lf 22542605918217) (lf 109962102112320) (lf 22542605918217) (lf 22542605918217)) (node (lf 1144019321196298398) (lf 6863008545114027376684) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6510321749) (lf 6125057697579801018376) (lf 6510321749) (lf 6510321749))) (node (node (lf 2885804043) (lf 3506497) (lf 2885804043) (lf 2885804043)) (node (lf 130304812916909) (lf 7527082313574408159256) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107668906181) (lf 918834384642506806) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 8781415867995595816972) (lf 16443580645) (lf 16443580645))) (node (node (lf 46731190509573) (lf 3482023) (lf 46731190509573) (lf 46731190509573)) (node (lf 33538661720085) (lf 98960341893148) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858300559) (lf 950352988990685192) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906480301) (lf 8781713106670514438158) (lf 15906480301) (lf 15906480301))) (node (node (lf 10478164980977407000588) (lf 878300893987373086) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105016045559987) (lf 7600869293167915466782) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003002017000365523092) (lf 1044951123436044330) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693418338862825560) (lf 7674728330355460833316) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 8781496953679609561138) (lf 11074084997)) (node (lf 128104984289445) (lf 954873085252239432) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926681079912863791333380) (lf 954857684640202796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843423) (lf 8781415865796572561416) (lf 1843423) (lf 1843423))) (node (node (lf 5167751181) (lf 3391821) (lf 5167751181) (lf 5167751181)) (node (lf 4228177935) (lf 900803493190172696) (lf 4228177935) (lf 4228177935)) (node (lf 99740291179273090748661770) (lf 9371954895824997842998) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257863) (lf 8707718963693170966540) (lf 15638257863) (lf 15638257863))) (node (node (lf 7822230218758660702340) (lf 3383707) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098981675319574676) (lf 900822184887795740) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 5436465225) (lf 122607358803980) (lf 5436465225) (lf 5436465225)) (node (lf 139654017663182) (lf 6936777493816350752788) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 105014032031887) (lf 927848736896958504) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548349) (lf 900806791725056030) (lf 1548349) (lf 1548349)) (node (lf 2023635) (lf 129757338796140) (lf 2023635) (lf 2023635)) (node (lf 2056437) (lf 8707709970787567370278) (lf 2056437) (lf 2056437)))) (node (node (node (lf 10134560903) (lf 3260711) (lf 8707800054874742849596) (lf 10134560903)) (node (lf 129205167022219) (lf 819738698689249304) (lf 129205167022219) (lf 129205167022219)) (node (lf 1630279) (lf 8264961099116549947444) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 7674728314962298044424) (lf 876647) (lf 876647))) (node (node (lf 2080497675) (lf 3424599) (lf 2080497675) (lf 2080497675)) (node (lf 92487031319406406334308386) (lf 819741997224149020) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 59929625468941) (lf 9371873833230728282170) (lf 59929625468941) (lf 59929625468941)) (node (lf 128108474212521) (lf 7674584203072756809742) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671546503) (lf 107212584779800) (lf 10671546503) (lf 10671546503)) (node (lf 1107989974220161174) (lf 1144024264971190300) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709085573325) (lf 116010289102868) (lf 123709085573325) (lf 123709085573325)) (node (lf 16846332147) (lf 6567788577942053109796) (lf 16846332147) (lf 16846332147))) (node (node (lf 1466531) (lf 918841538447507508) (lf 1466531) (lf 1466531)) (node (lf 103916399665325) (lf 774711499179786280) (lf 103916399665325) (lf 103916399665325)) (node (lf 5973286937) (lf 1071972722408276028) (lf 5973286937) (lf 5973286937)) (node (lf 14093884494345342271550) (lf 1098975077511102506) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 855787295105073212) (lf 1106053)) (node (lf 3691323431) (lf 102265520652346) (lf 3691323431) (lf 3691323431)) (node (lf 8523341883) (lf 1008898681950699560) (lf 8523341883) (lf 8523341883)) (node (lf 1810587) (lf 8707493781512778776584) (lf 1810587) (lf 1810587))) (node (node (lf 92919001325701) (lf 3277113) (lf 92919001325701) (lf 92919001325701)) (node (lf 103915728511147) (lf 756688304577249304) (lf 103915728511147) (lf 103915728511147)) (node (lf 99135754527527676485877828) (lf 9371873829932193398836) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8929278100447367282850) (lf 7674584201973245181964) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10134659219) (lf 3424615) (lf 10134659219) (lf 10134659219)) (node (lf 7852171315) (lf 810742494416699420) (lf 7852171315) (lf 7852171315)) (node (lf 8707854109071898132676) (lf 8265096218100487585864) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 9002812826777043746830) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080595979) (lf 109964249595932) (lf 2080595979) (lf 2080595979)) (node (lf 335897) (lf 6715389548831227346974) (lf 335897) (lf 335897)) (node (lf 102762974726248130400632852) (lf 116010289250342) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974951) (lf 7674647265562168016932) (lf 974951) (lf 974951)))) (node (node (node (lf 872488965) (lf 3457297) (lf 1062963873080770640) (lf 872488965)) (node (lf 57727112241161) (lf 112161125400640) (lf 57727112241161) (lf 57727112241161)) (node (lf 175926223028284) (lf 7600878308063751618604) (lf 175926223028284) (lf 175926223028284)) (node (lf 6241820701) (lf 8560027915313891016712) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624254603) (lf 3227973) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 819738699360550936) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035209) (lf 1144014369366474806) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676933) (lf 882802293383659532) (lf 15906676933) (lf 15906676933))) (node (node (lf 83418980840616371454885892) (lf 3252619) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103915996995749) (lf 954862082686615580) (lf 103915996995749) (lf 103915996995749)) (node (lf 131405532717199) (lf 950362884595482632) (lf 131405532717199) (lf 131405532717199)) (node (lf 909415) (lf 7010501419716539875348) (lf 909415) (lf 909415))) (node (node (lf 10478164998020038557708) (lf 89620801388574) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 103916399583387) (lf 819741997895434270) (lf 103916399583387) (lf 103916399583387)) (node (lf 680007) (lf 116010423550002) (lf 680007) (lf 680007)) (node (lf 8523833403) (lf 9002947946860493013028) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13221601413) (lf 3473695) (lf 9002947954557074407474) (lf 13221601413)) (node (lf 1044931881915957412) (lf 954875284275494988) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 125907840344261) (lf 8265042159511796252716) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 1044931879700856840) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835717) (lf 3359055) (lf 112711552835717) (lf 112711552835717)) (node (lf 1360121175145234446) (lf 1008889885857677336) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 15772278987) (lf 954865381221597242) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 8560226075896518934540) (lf 16040911015) (lf 16040911015))) (node (node (lf 2080579607) (lf 3506559) (lf 2080579607) (lf 2080579607)) (node (lf 1499191) (lf 1008908577555300380) (lf 1499191) (lf 1499191)) (node (lf 663631) (lf 936825693877698572) (lf 663631) (lf 663631)) (node (lf 7449976913) (lf 7010609506107596963860) (lf 7449976913) (lf 7449976913))) (node (node (lf 1294488) (lf 94562496806956) (lf 1294488) (lf 1294488)) (node (lf 33539064504365) (lf 1008893184392560670) (lf 33539064504365) (lf 33539064504365)) (node (lf 2023623) (lf 950362887414054962) (lf 2023623) (lf 2023623)) (node (lf 2007277) (lf 8781587019075087368230) (lf 2007277) (lf 2007277)))) (node (node (node (lf 11208351879) (lf 3326251) (lf 8781695117560772362300) (lf 11208351879)) (node (lf 8633913990596238000266) (lf 918817891967795224) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6912860231) (lf 7822257255745224917044) (lf 6912860231) (lf 6912860231)) (node (lf 106994141370981130044981282) (lf 9002947931467330224136) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 86871016292486) (lf 3391835) (lf 86871016292486) (lf 86871016292486)) (node (lf 100617462112403) (lf 918821190502694940) (lf 100617462112403) (lf 100617462112403)) (node (lf 100344827939109294114947084) (lf 927851479636181056) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108541313192) (lf 8560036925811680657422) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1253401) (lf 89620801110044) (lf 1253401) (lf 1253401)) (node (lf 4362526773) (lf 1144026463994478620) (lf 4362526773) (lf 4362526773)) (node (lf 114912791199944) (lf 950373880517230612) (lf 114912791199944) (lf 114912791199944)) (node (lf 9224480056519836713138) (lf 6567806592340562624548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88255274378863047984037892) (lf 1144021519816441908) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916332548268) (lf 6862999535715749363752) (lf 103916332548268) (lf 103916332548268)) (node (lf 14564368537) (lf 1071972722542493758) (lf 14564368537) (lf 14564368537)) (node (lf 17114816703) (lf 8707709972986590625834) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1062952877964492860) (lf 1597573)) (node (lf 127004935774343) (lf 927848738104918074) (lf 127004935774343) (lf 127004935774343)) (node (lf 69823216672799) (lf 9371873823335123632168) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728715) (lf 792711608869699592) (lf 1728715) (lf 1728715))) (node (node (lf 756688309476966532) (lf 3178813) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 95119232770189) (lf 6715389545532692463640) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147973) (lf 837769590544482358) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 7674593209172499939340) (lf 7047258149) (lf 7047258149))) (node (node (lf 12013723795) (lf 3260781) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412517) (lf 900814488306286620) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854107422429315212) (lf 9371954907919625748556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 7674701296663068655630) (lf 7315497005) (lf 7315497005))) (node (node (lf 12550660251) (lf 113262784528412) (lf 12550660251) (lf 12550660251)) (node (lf 34638710399019) (lf 7527046288075924013086) (lf 34638710399019) (lf 34638710399019)) (node (lf 119311307415701) (lf 1062965521677123622) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800631) (lf 9002812838871671652388) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1409392645) (lf 3227925) (lf 1071984266475061352) (lf 1409392645)) (node (lf 7046766601) (lf 116559171977280) (lf 7046766601) (lf 7046766601)) (node (lf 614467) (lf 837764092986343468) (lf 614467) (lf 614467)) (node (lf 1843421) (lf 6567788562548890320904) (lf 1843421) (lf 1843421))) (node (node (lf 11476885643) (lf 3162439) (lf 11476885643) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 7822239225953552613400) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262138234951729288) (lf 7822338321638029361206) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 1071953477733564428) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573477) (lf 100059853537308) (lf 134702322573477) (lf 134702322573477)) (node (lf 8781650092566125297806) (lf 950373879711924232) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735147) (lf 792727002838024212) (lf 8523735147) (lf 8523735147))) (node (node (lf 10551960982613777399822) (lf 927848736225869854) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001528610987) (lf 7822239229252087496734) (lf 138001528610987) (lf 138001528610987)) (node (lf 974871) (lf 122608298623038) (lf 974871) (lf 974871)) (node (lf 2056435) (lf 9003083054849314373668) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7231862348606289805445) (lf 3195173) (lf 7674701321951836094524) (lf 7231862348606289805445)) (node (lf 1044931881915941000) (lf 1144027568137027662) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 125908377247941) (lf 8265069181109560524844) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457315920) (lf 8707664918298619166728) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 918828891447050372) (lf 3490127) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1360147564766478350) (lf 7822338305145354944536) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 1679437) (lf 7600959380553625829434) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 8707908114877520871436) (lf 1908841) (lf 1908841))) (node (node (lf 3691241495) (lf 878288798956634136) (lf 3691241495) (lf 3691241495)) (node (lf 4228309031) (lf 113254932676636) (lf 4228309031) (lf 4228309031)) (node (lf 6510223437) (lf 1098994316951322636) (lf 6510223437) (lf 6510223437)) (node (lf 202317522370664) (lf 9002857866071852417044) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1835160) (lf 1144008874291871788) (lf 1835160) (lf 1835160)) (node (lf 35738221977629) (lf 9371864810638310735902) (lf 35738221977629) (lf 35738221977629)) (node (lf 1777753) (lf 1062965522482430002) (lf 1777753) (lf 1777753)) (node (lf 1941693) (lf 801737502104109098) (lf 1941693) (lf 1941693)))) (node (node (node (lf 7305658333200028598407) (lf 3408175) (lf 8707800055974254477374) (lf 7305658333200028598407)) (node (lf 24741897609229) (lf 1143997876691763224) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503794375) (lf 918833285130879028) (lf 15503794375) (lf 15503794375)) (node (lf 1876163) (lf 6272532573176966791180) (lf 1876163) (lf 1876163))) (node (node (lf 113260302033030) (lf 3375457) (lf 113260302033030) (lf 113260302033030)) (node (lf 102816619585683) (lf 1144001175226662940) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912724082829) (lf 927853678659469376) (lf 114912724082829) (lf 114912724082829)) (node (lf 8255283307) (lf 7674611224670521081870) (lf 8255283307) (lf 8255283307))) (node (node (lf 10268893333) (lf 94568939094044) (lf 10268893333) (lf 10268893333)) (node (lf 4362526745) (lf 1144030862041055260) (lf 4362526745) (lf 4362526745)) (node (lf 1728595) (lf 1098994317488193556) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 9002776810074652622884) (lf 7852433461) (lf 7852433461))) (node (node (lf 95119098552453) (lf 878304194132918326) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356244511) (lf 819747495453573160) (lf 35738356244511) (lf 35738356244511)) (node (lf 761931) (lf 1044951125986181200) (lf 761931) (lf 761931)) (node (lf 140204578889919) (lf 8560226092389193351210) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 1597575) (lf 3293449) (lf 1044939578966605886) (lf 1597575)) (node (lf 1035920284480454790) (lf 954870335869190202) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 140200551866527) (lf 7527082324569524437036) (lf 140200551866527) (lf 140200551866527)) (node (lf 1663131) (lf 8781289765007005958152) (lf 1663131) (lf 1663131))) (node (node (lf 900812294652502148) (lf 3375425) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 103915728511141) (lf 6715425574329711493144) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595147913) (lf 7822257256844736544822) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 6936741460621285212172) (lf 7852564549) (lf 7852564549))) (node (node (lf 46731190509587) (lf 3375473) (lf 46731190509587) (lf 46731190509587)) (node (lf 7852236853) (lf 1008900880973791260) (lf 7852236853) (lf 7852236853)) (node (lf 100948774286038799349235726) (lf 14161412191) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307900154029) (lf 8707800029585975410702) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 33537051025429) (lf 123158389325852) (lf 33537051025429) (lf 33537051025429)) (node (lf 67624059232299) (lf 6862999530218191224862) (lf 67624059232299) (lf 67624059232299)) (node (lf 134704470204565) (lf 950362886877184042) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783927) (lf 8781496945983028166692) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630683653) (lf 3375389) (lf 7010609522600271380530) (lf 4630683653)) (node (lf 97318121824393) (lf 139648916504640) (lf 97318121824393) (lf 97318121824393)) (node (lf 1613893) (lf 9371783753541599313964) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 8781397851398063046664) (lf 794719) (lf 794719))) (node (node (lf 1946263563) (lf 3457353) (lf 1946263563) (lf 1946263563)) (node (lf 7449436199) (lf 7527109335172172431384) (lf 7449436199) (lf 7449436199)) (node (lf 5302231115) (lf 8265069186607118663734) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 8707709956493916209164) (lf 7449927719) (lf 7449927719))) (node (node (lf 117110136283269) (lf 3187075) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859460757) (lf 954863182198259740) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750412365) (lf 950340894631034892) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452495) (lf 1044931880506163220) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12819095707) (lf 1144021518340046878) (lf 12819095707) (lf 12819095707)) (node (lf 9224227824150620029082) (lf 7527109338470707314718) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777863) (lf 122609506582608) (lf 1777863) (lf 1777863)) (node (lf 17114816747) (lf 1044931881714122790) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1543626759) (lf 3326245) (lf 7674728343549600366652) (lf 1543626759)) (node (lf 90068884532266470469812234) (lf 1144037463741677664) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7822338331541218279556) (lf 7379517383576880857140) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843417) (lf 7674692286165279014920) (lf 1843417) (lf 1843417))) (node (node (lf 122887) (lf 3424597) (lf 122887) (lf 122887)) (node (lf 11879678120) (lf 9371900836136794882072) (lf 11879678120) (lf 11879678120)) (node (lf 59928820162629) (lf 7600977394952135344186) (lf 59928820162629) (lf 59928820162629)) (node (lf 860201) (lf 792714907807285262) (lf 860201) (lf 860201))) (node (node (lf 10268893319) (lf 878301993096364056) (lf 10268893319) (lf 10268893319)) (node (lf 100617327796375) (lf 918844280247222300) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510223433) (lf 1062965520066510862) (lf 6510223433) (lf 6510223433)) (node (lf 1990771) (lf 8781587009179482718228) (lf 1990771) (lf 1990771))) (node (node (lf 417827) (lf 98960341893155) (lf 417827) (lf 417827)) (node (lf 11658630518499585720364) (lf 9371900839435329765406) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 5973385241) (lf 950367286131720252) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 936845490925469738) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4899020805) (lf 3162419) (lf 8560226106682844512324) (lf 4899020805)) (node (lf 59926403964941) (lf 6862900447727854010392) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503777927) (lf 1144013269854847028) (lf 15503777927) (lf 15503777927)) (node (lf 1892547) (lf 8781289767206029213708) (lf 1892547) (lf 1892547))) (node (node (lf 5435940873) (lf 3490145) (lf 5435940873) (lf 5435940873)) (node (lf 8929061901273753084066) (lf 837761893560287260) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 130306155323589) (lf 954876376337989696) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 846773496498847758) (lf 16040960235) (lf 16040960235))) (node (node (lf 119307280490633) (lf 100060054863900) (lf 119307280490633) (lf 119307280490633)) (node (lf 450585) (lf 6862945487022662680606) (lf 450585) (lf 450585)) (node (lf 1990867) (lf 950357388916310052) (lf 1990867) (lf 1990867)) (node (lf 134706483601589) (lf 882802294994272292) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99517413499013) (lf 900827140072210486) (lf 99517413499013) (lf 99517413499013)) (node (lf 69823350956087) (lf 9371765736944066543656) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007691) (lf 1062977069569114216) (lf 1007691) (lf 1007691)) (node (lf 2089185) (lf 8781695107665167712298) (lf 2089185) (lf 2089185)))))))
set_option maxRecDepth 524288 in
private def p40866 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20244038881001a19b417451499c46395408681db1a6e34ec13682690d0a1c3c3858393076a39b417288811012218c25d82cb00b23864015811b0ba2072429980f884cf39ac0f08011009a01541368e0b1cce144c38584e5050e099c73651479cd61ad434c81e1067a082c008804d00aa382c733851309ca307c13f8e45075209a28a2d1430f9e39ba8a1c6990f4a39a412382d8a28310e402a86b708c144fe3fa8800a27b10e402a86b708c52c667058e2303422c647335129927e21a258cce6b0a2613941438b1897d31a640f0805117d239ac358820704160d0489e8e6ea23b25044404be980a21a640f08be9068239bc89e911b840e1aac89c4be997d2382c028869903c2080c11c8e39223a391406880a92235447634c81e121262fa470580ad04d92fa6028869903c244748948e4500a21a6419d83411cbe39bc1438be9227a2e5a5f4ce6f017a1c4c34c81e11cce144c2728be9040e44f612391398f4a39a25f4c69903c219c433986ab03fa39a45f4822d1c7244be10f801904d944a6052827f225244bc19d8e5ea253014434c81e1223b082c413c6ab0d6a44ec73445198b860daa289c5190c16144a34cc1e104e60a8c14f82a1051a39ac72f8e0b1c8a1bec0529129223a399c35b8699041208e41238e391cd2209c71191390292167c89dc7a51cdd44e60ee810b022639541cd835304be21ac497830911060b9289bc4cd0a29209e73486930872382c72f8273023a068401b882709ae118423285ed097217448729133857a0aec70c8e65226307140e74827814a1bec89b4813904e204c48cc9190e311a6688e8e670d6e0a8c735829f1cbe0a84705828d1c8a44a405286fb04e60c1c8978e232262395419b8e6f0d32388c01b81a1014a1bec1398d37226644de38c80cb123244d647a8826a26710e426b846108ca17b431d85a4a26300dc0d08439014a07741cd810d04be21a44028823106a032c09784d70b061192897c3070df6077419a83411caa39bc1cd876104be21a44358805101a225c44183df06f20b9a88ec2a11c160a3472280a5054639ac37d81dd053e397c139869b09ca44748958e550736097c896c869100a244438c512b807610cc19a83371c4639bc0d085890196112c41288af925e22ba88ec2a11c1600ec1518e6b09ca1a6c219829f1cbe0a347229129014a1bec0ee827303c244ac10486750d6a39bc38c8911122a20144068869115e097c22583930736162472a911d1c4544ae1508e0b00760a8c73584e50d3610cc14f828d1c8a09cc0f08239048e38e473486bd2256201445686dd088d44ae7358e0b09ca1a6c21f8433014a1bec0ee8e5f10d2241415e825f0cde386415f839307361d7c7368e550606006c010811301e6388c29781a1063a144c5955129814a1bec0ee827303c2004c016805503fe01447338e2308661a6c27281a10196208c4128805101a21a4457825f08960e4c1cd85891caa39bc891c7690605314e0288e23009a382c01680110866078433986910d621ad47358e6f09ca162422588af101a24541368e450df609fc38c4b9783c2015435b820693a7029470582cd85420b6a133c9d3057e0b2c7228e1904ce02cc13442678e1639b43878d3b04ce0b348918e39059239941d88e5506a630b420e8b9718aa01c439d853318a5449e48a9125925e2162891c70b0e1e0b3473687051cd619ec4e9806f043e3934120874d1cd12e5e20d80ee859b39b469d8e190a6e0b346298e650e7603a462a841f172d448634e803d03e5447e38780b904dd44760898302a2370af470c4907901a241c33751199c3239b488bc0b3222b1c2c1365113905244464a38848a21f1b0c37440f78d521ba207ac0f5003203da886c769066e1e22685c5610ab6153c6854a8b87160de41c68a8aa2170df41c78aaea2131ba412386a5056d441e05c8622a20b02cc3828270917f249c45f46f1803e003c35984628ddf1bc433886eea207191c2bd85eb0ba944063238567099214d287fc0d30c6a075287ec6492189129e25384970ba943ee38587449b7736ec6dc85d4a1f30ec4182868304e143de8748740a1eb0f0c879c7c50f861a3a878d0af039643be0ca802a89771af410844b5897616fc25a50ed8872167c3598464a1d71fcc40050e98e121c1c31150e7899e188c383853aa1cb17d40c150e391f243864a188dca1bf065405d50dd8c5e163486dc1a721b3237c49b8842a1af18ac0d3865121ab21044a188f8a1a7134429d48d783c2078c12947eb8c9617543f586228fef192c2ea87f70c45205e40b88d6a1a317c42b484752186431c25c84cf219f1b0c3a150cd827a060a865c64908ea13242b28534a1930fac1e050c78c8e15a4862c4750a71430e23a86470ad214d2860c7bb0fb942fe264850ea17b1f043b68302a17738d41168e4e8e931c2c13847478e9219ec3a350b98f3e10a285bc64503221ebc0db90b58fc642ce4288901129d42c60c683d107450ef6387862287770ef431083baa15f058c0c981caa15b1a9c37450ab8e361c8434750a9a1522d3c1e58b1ea1530f341ec8c3ca14f156c852c0c50209428e32281872139428638e87230d1d427e04a84b6a13b0ff484b509b8ea21d3c83650998c7e17643138652a12f055c0da5095815602bc31150938d0e19cc028820aa123044c180508f83b207ba846c04b01a5) (ReplayFast.packedGroup 6 0x22ce26b84e522551de60d0812d1c5a076434e8039063607cc42d891d125a2164497882503ce19d434186890ebe1da41388e6f002202843bc912f019511961488e0b051e397c71181a1025a38b40ec8273052639ac34e8039063607cc42c892f104a079c69b8d3b1166004401280a104ca0b1c065834d09ae139473386b308ca118434785950f4211dc25c85d50d921b0c1ad8e391cda0b2473248b38522382c1478e5f1c46068413982931cd6079c13887490ce619ec3798e6d025a38b40ec869d0072397c18d81f310b224bc44c89151a6e34ec1f287190e9a10b42728e691cca399c1ad835d10c3129c3744597825a38b40ec8273052639ac34e82911c1600e41478e5f063607cc42a893f10c2464c42d891d125a2164497891503ce044c8ca83391cde465c2cb8e65116638e41129189069e0bc48b682710e921a14736802b0d7e0164108516d825a38b411281d904e60a4c735869d0522382c01c828f1cbe0c6c0f98859125e245442a893f10c2079c012826522da1ae433386bd0d1e1c6473484e50d52399a8c4c113025a38b418d81e7060a1d7c3bc8583028522ce0f38359060a43e433e80190441165e089812d1c5a076434e8039063607cc42e88f51166216c48e892d10b224bc44c891503ce34e469b8d351a7610b41ef83e5073206340d181430b0646243bc8e670f4a1d7c33584390b2e39a418287190d52135c26e84610c0a125c477894312421d6c1648e3906be0d842ea5197825a38b434e801100a6399c27287190de609c28cac11304e60a3c72f82931cd60a447059193025a38b40ec869d00720c6c0f9885b123a24b40f3830322461a0c3af8e6f0ef2160c0a3801104e1464e0968e2d03b21a7401c831b03e62164497889907260ec4732842d07bd4646059826ca31f0a4470581a107c5463615d8e64a317088c16e5189886613942255187838a03ba8c2c623212a13ec06b518391ea22ca8c0c6a510c945fe44c83dea2fb2c6442a517b89fa1434311517988ee12e28bbcbf117de0f3457d5175822645ce0258140a2e31bec38c516f8d8a1a3a8b6c1e7025a38b40ec8271004202cc1828e19069e0184108516b852209ba8b4c4790055459e05280caa2cb19f433a86eaa2c710cc2c48448a2c3079c33d86830442006c182515f9cda0b0c73251498d5a04b4716802d008200f401c8e671c46382c21c859f22910ca60ec86a1065207b28aec5ed0ba9456e029859f02911a46364812d1c5a07640f981eb0d22088c37550ed80a643b28acc19b033200aa3fcc7f90e85455e34187429007200c006412d825a39328aac06f04da19ec110515383320efa8a8c6c3104d453e0ed835305cd201e403800ca29b1c34311514b887245262858464a28f0784028833b041514262f685a489f3142427c862290ff24fc43f51458fea10928a1c61d0a2944be26b912ea27719bc488893f120944be2c1858922571194733511b80e2175288cc43908c9395603a85d498a71b0c3764be980de087a48dc6c91cd1205640a891a963324fc430490d83c2015435b820890cb1b0c375480d901a2192442c66f102a2432440c43b00e214c43668480904f1fd43a147018e021c0c31146998d1e00ac10c868f00561e841eec16b06d50b1e01082610605099e0f086b50ed2082c0098300825b078434c8be91c4604b4183830d063a0c944428e551cbe39bc11c86b51c72082c0099123074e0b1a096c69903c2099c11c888513a639141ee8e65104e081c007821f04361b241ac8e691caa04b41cd8e5f067a44ea096c69904ce274c722823907ba39940f08827040e003c10f86cf1cda1bf410d83591caa013470580a5069e2c644428b971cce2fa4711812d10120cf44418e5f101a09ec435825e87bb099c58c8239110a22041ee49d3847207844e982070ce219cc8974b198472221434c81e103ba077c7228e5513a6081c3388673043a0bb413549d3801e004410f867b04d9220611c88850d3207841c988811c8a09ac13486730022081a440c39707422202442c699172e399c0f0820518a6080a440ce55065e397a1eec69904ce08e41ee8e6f03c22204026911a91032fa434c826704722e5c0f08881069e0d4472a832f1cbe2c643588207001e086a440ce0b17d21a641338239172e399c1ee8e6f025a0cbc72f8b190d621e9473488058d921baa096ce231cde162434f803f08663954086880910fe201441a88ad025e04b422580c9071e0e345f343dd84ce08e45f48e230d32078435a8207040a00440268337067a382c72a8e5f034204341ca8351085a0b9443f8805112e0f74143827b1cd63914411c70504d90b1e1638e649013043417242c785760b1c72242678d3238e4133880910463912407c80f1109208e0f08e65058f0b2416391189013099c336ce65057638e225dd129112d099e8a18e6f1c72076c5f48e230d32451473591471cbe099c722827d097600b402680551c16399c28981a1014a1a6c2728c1f2256032c72a8823021a0d4c1cd880510fe0b9225dd1431cde45148a38e5f1cd6099c722827d0df61ad471c81db17d2388c34c81e104160cdc72a810d06a60e6c1728883101a21ac4e9825e84cf450c7379145228e397c35a8e3903b62fa4711869903c2099c103820b0446091c19b8e691caa04341a99149014202cc0568e191c16018401b84bb10c6)) (q (ReplayFast.packedGroup 6 0x119635386ea87330764172800503e50d8638280ad053a09ba085c10b1c990b06367874281b302dc31140d581aa004406c410b82160b6a10dc70504d5042e0968e2d03b209cc085816f04360a3c15382a51c8a39ac705869d0df600e405282c11cd208cc0f7885510ae24fc4a08869111a097c1c983611cca101c1fa839106420c8c71184dd1cdd0d8610d828f1c8a0a9470580a504e604b471681d9054e39ac37d80390d3a0b04734823303de215449f886904be0e4c3a68e6d0fea10941ac913085830d8410d828f1c8a0a94705812d1c5a00e41538e6b0df61a74085827303b234dc69d82c1074e0e6471c822503de216449782bf122a39b436186f907ca399c272871887cb1aa4430439983ce0d64364824104390b0610d828f1c8a079c732918d1c720b04232436184360a3c722810b03ce17042e9876b0306044c198830321220e9c1b0866c8437042c13981e7025a38b40ec8d371a76397c18d821b1c8a0a4c1488e6b1c161a7401c81f310b224bc48a8899073239b437a874d0e3239a426b84e51cce10e4354859707261bf41f281a11c46044c029817711661bdc09e84e68dfb34dc69d842d1cca1a4437b86f982ba0d6c21146f78d5210e4253845d08c217bc02981828d231b143b5835d0fe61e8a2cbc12d1c5a086c72282931cd61a741cc8e6d03b209cc72f831b0522382c01c81f310b224bc48a874d1cd21bd438c84e51cce1aa421c84d71132042c0f38d371a76463c1ef8e23085a044c0298e65116611841d88177027a129c273c76b060513760f3869088cb454470c4399843639140968e2d03b209cc72f831b052639ac34e82911c1600e40f98859125e226438586f7073239bc23283b11cca10b42cb4399825a38b40ec8e5f06361a7401c81f310b224bc44c89150e32139c26e872b025a38b418d8d391a6a34ec37e8e65085a0f941ef818d0732209a37bc21b1c8a1c2c395812d1c5a07641398e5f06360a4c735869d0522382c01c81f310b224bc44c8d391a6a34ec37b86f90dfa399421687791cde0f941ef818d0346209e3d2860511de250c490875a8ef309cc72f821b1c8a0a4c73582911c1604b471681d906361a7401c81f310b224bc44c859688cb1da410d8e4503ce09c401082c7060a0ce423246fd8e16079c1d887f504e21d0c3a380b301721b3429a45978ed204b4716831b04e6079c1f283df03420e4c711827106720b1a10dc21b1c720afc736812d043638e48c682bd1c32096469b8d3b0fea44e437f82b70152071421480ef0766003c87f90e886531bfc15b421b825a38b472f81e70dfa086c1198e690d9245444968e190582399210dc12d1c5a0c6c085816f04e60ca442b8941111a165c0f3821b043a01bc36788268dfb397c13987790d9e1bf4413ce6d058a38623bcc10b02de397c1118273025a38b418d832910ae2504446859710aa24fc43481e703b208840378e19014e0b0473282c51cda45141c9825f0de6209a2cbc12d1c5a0c6c1a78359072210b4732410b83ce44cc71c859700de246c0858e4504e604b471691491cbe0c6c1948859125e22643bc86fd80de086c48d812d1c5a0c6c1948855127e21a433e82150d9e39b437e82c31cca457c0109186a2bf079c0968e2d03b20c141c9825f0142461a10dc1e7043e086c367835922bd4546364824117d1246e0f3812d1c5a088c119891b043d45260858e45226638e42cb81e7229239941618e6d0d9e2fa41208e690f4a1f4c7375149854e39ac8998e390b2e01bc0f383590436088412086cf1cd21d347364597a26638e42cb810b1c8a386416082c51cca39b43678826865304b471681d9065144ce08591331c890ca60f6832903d61a7473791491cd544e68a8913184a60b72897c0b50a5a44ae077806d0ba9226e48e889a8d23044c19c91228b2f042c72285971c720aec73282bf1cda44ac15e8e190d22106c0e74691838a1a44214512b821639142cb8e39057e39b415d8e65057a38640e2842b0d231cf407a4597825a38b42cb8e0b054a397c18d82a91cd61a74379867b0216391413981d90d2207cc0f68003044624b4732842d072e097c434893f112e0f7a496c1e706b20872348c2a51cbe1bcc139812d1c5a076442a893f10d224b412f83930d2124b642c892f113204b471682a51cbe0c6c33d827303ce029c70c806f0ef308841ac8e65085a0e5c1ef46918de604b471681d904be0e5c3bc8e648b2f1bcc0858e4504e604b471681d9007202942cb8e6b054e1bfc72f8e6d06361a4442a893f10d2097c1618393057e399471c877986b24582348c273025a38b40ec81f303d61a5c1128e690d2238e22cbc10b1c8a02940968e2d007202f4379867b04e6079c0ec87130d3a0adc2cb8393074e097c732886b125e21640f782c10576088c70c8be91c71165e139810b1c8a04b405e8713056e165c341867b03ce0c0c18283331cde1de473282c10576386471c8be9048244e23bcc3591c720af48988e188b2f04b4716869d0072076400981131c460c840f98859125e24540968e2d0d3a1bcc34286731a6e1c6426b84e51166399c31d84610bda1f4c2d2412f8c661692085c27303ce04b471681d9051e0a4c1488e5f1cd6382c18d869d007207cc42c885b125e247448a88392326165c71181a10ef211941828021002600a40858271025e19cc37985830e32) (q (ReplayFast.packedGroup 6 0x46fc75848dda45e48844e0922f0be61b7c4e686370f761e341be8c2902c246f460e83e905da48cc3b887850f4e311c49985790c5e250c46e858f023a47b40c152338fba0d141a38051246516962f9857b0b4a04748d68c4323fb18c48fe51bf8c8a14f42b491bf188934ee3178d3aa4931f3c2895247825234ea922c441091d490e09481a8a48318f431d8c430882311a91fd0cb188948f630787dca45b0d1491683469023003447a8810a3331e148cc523b8776066c88ac1e5222948e63c0868ea3c315ec31d91e09a6b191469a523783361334311522f97ce48ba69ac78b0b6e34d41b35235823a06a2917caf9036227040e9922f1001425e3228417212d48ce3588206a18b431462252318af204742c7522f870a0df460e91ef185148b60288206a4571e2c3c885d52453058461451d98c8a476290fc84110552be657c921f17ce2e4a419c8ab1065233e4a388cea43f2f9c90f52278d861d02912c7bb23270fa48c952238086034290ec6430f1a4872411c1e51045487e90f89c0a4431ffc625521f839a2f8290ec7330eb61f9c8b0891ea437180c2fc81a8a3a71534315863f097e485c414882f128e249c46788fd0a3e16a43284af995f22f9c8e952198af2177409487770c5e163a8d6c57b2359485e0628543020921662bd8858a42b1b8c2f2808508d215242485213809e03428e9c3e9183a46f61c289c0a3571d6c492c92712493ee67dc8eeb058a3f0a57cc9c115f246ac1c58b928b43114c2d051ab97ce1eec0cb841f077e079c88b91aa8a1315ec31d87850a11445e3cf9117236546ae4e0837d185146662bd863b23a542ee7df823721752be64e08af90716312a57cc9c107162be25f3c38b13812f964a6887b924e21ea57ccc4915f22e4a5f0c38f15352be60cb862b0bc6190c3dd865315f20efc1be8c2905da2dee1c28c1c95f323dc4a389450f1a190c1f891bc93832be45f38be1078e27045bd818723322f941fb8beca3332f9c8cc8be0950f1d343a8907693832f9c4e081cd150d2fb632280e1235610ba5f0cbe117da1ffc4e051178f8210740cb91172409484620890b58c8642d25f0cbe717c22f9457c920f8f1a483632183f90f5e1f8c905c945128e227c5f1c3cd085d2f8657c8be724162f845f182ed0f76483c1df819716f610145f182ed0f760efc0cb8b7b030a4832907cbe307e2106c5bd818724192a1e1c68a86a41b1e34428c64301c206dc4288901129e46f2905c38117cd48262f1863f0c56194c47b8947128a480a903c13f026e00aa902c64d02d2065c0e55203881e1f8a900c6dd092147fe31d87dca3fb03140d351bf928a233c39880e30fc217fc2904beb8992188a4e0cbeb0c7e2f9c57c91d713820f1c8df8be523130fd48c451fb8c3e145a8c4d18911fd46fe5f389c123330fa48fd49c195f227045f28be7079a46645f382d9232f0fd480749c197c646fc3cf864b23321f043fe8be71382465c8fdc38117c147e63bd868ea37f2fb45f38403237d46665f191f917da10745f2842116f606441f88beb17ce18fc57c862b079a466421751f987e246fe3c68beb0c7e2be48df91d6a3ef20fc0d54365825218bc3bb8d3a86c70d8c2e98364a38f471c3d350b5a16a06d28fac6dd0eb547ce3ff8428a3e322cc21751ed87d247b41768047068547be176841d111947b61f482ed068e0d0c3c18206a2bf10748af51eb8f3e1ff28f4d0e11265479e4a1889291cb251c47285b8a3cb1e643ce868ea3c7180c8a451e18bde1692454c8ab1151477e4a688d5924e23525f1cbe306f22f9a8eec18723b719142f1862b0ca623dc4a3884923b3104c84b51d78bc618ac32951d58c7e1e443d7840b0fc645b43295117a22e0f02858c2e32161474e09e85a4a3a3190c20c9138a39f0bb41a351cd85da0da28e5c57f0c45472684a802aa38f16cc2484909911e19bc48e8908a38b020c0ba51c38d5608128e0c5e10abe19428dfc8f7128e25148dec7330fcd466644f88a7128e240442488ff233206d28ddc7330eb504be2bd812e90a722ac429483d926e20f2711c9471c4522ce4598944a31f463c42451b98f7e1ef434751b78afe1ef43b751b590a246268c4842ea367192c3e0841f0ff946c62bd86390b4946be2bd85a4a35b11342d051ab914e34e40db51a98af616828d3c90111fd469608982fca34706341e681a8a343210441d519f829e44c204fc16708f2175204ec09d001e027a8cec64501c206e28cdc72b0eb546662d68652a32f0bb41df83bb0336445269dc5791a75465617683baa3270bb41df518d8c8646328c7c94711ed388e3218e22a31b194c47b89471c4721244a28e22a313240445351879c5a23728b6c8f722c3251c4a2515f85da0d9a8a4c6430f2e105c3f151398e661f92899c475097144c632283f7032206d2737c8f9213139ae2498e6791ba250c45d48df926e237a732c62f1c8b15e42ec858f1c73438c84c4e2d92862522711c1b50b6e1f8a70cc8dd1286212a69dc58f11be24dc42181a89a7324044284d3587e206d2420c943108124b603c8106923723fc480893a9167251c44f488d82c21e7c1b348699092251c41f48618336134c31141ef808207ba42cc639089a168a413c4d121851de605691148dfb1b4c36885d48df31c2c3a146f78d061a1c08c83028cdb012c06b4597815a0342273c87f10a9) (ReplayFast.packedGroup 6 0x4ac606d8106a55f0b6c72652ad8996188a4a3c16b128d4aae4a78d39037149268d6844d24914aa61c38c1ca54f438c2c552a5a2da194a951c58d21c223e432952a18c4e1ddc93f529f8a46477c3f2529d8b1a438447c86509ccf18b42208e670b194a6e28e87552533205c4945293a5261ff294bc46924014a560b1802aa5271cac2915291a1c2230c242858ca51f0bbc08d528d8d661182945c72b2513132429952878e6a148a942c7af081242d2941c6010a3d4a0634b908ea4ff1944871858ea4fb058c08d527b8d9e088293cd0e90e8949de1f881caa4eb047409091af0f0a3072408c81111d549ce085812d0689482690492719a72253c937c7330fcd495e425884d21c2230c2c6846724ad488620c9220a48f1b5c36e84b518810f7610983dca3af02b406b5155a2aa1e9a8b5c0550d6e082a8aac5b3091d448647d8656a2171cd428e5109897e147287cc05308c143c6264853491171ccc20a87e69007200c44544f589ea188a873c6a908b943760fe81fb2231201e403881aa1af169458a50cd88ea12c285bc0450092168a722c06b0ba9251e0b2802a9287442437749418c5e491a49fc64d21e124de2bc90dc926b18fc86b492f8c4e3912493c5e323a9247632490e69227079c87c490f882242da0f7c6a303dd242e31f91d6813f193404f490583ca455210dc1e5043524060f2916a91eb0e2c88542c780460b1a404c1df101123ce0ec912091e317bc86648ef839a2baa0dbc645036d195e31f865685d3077c17442e783be0b9a175c1df05d50b960ef82e484bf077412f44478866111a224c4330891112e219844a8b2315e42c841ed83b207b20f9c1d903e5147e320851e8b1f15e42c7458b8af2162a2c9c5790b25195631f86548fc7190c3f141b38c8a06ca0dcc64503711f9632187e48fc3190c3f047e98c861fa2292c6410a49148e32085228a3b190428e45218c8214820f8c1d903e107ae0ec81ea916f240445b4831920220c2460c90111810036497800c906f24bc41b481d925e2072403c941100d215e4a0885691db250448948c9924e2322439c92710e520be493882e8d8324dc36048c3926e230a473c937126923164a188c4918f250c4634871928621c244ec94711cd22464a3889090eb251c43a480b913a202a45ac89d1169207e47a881e911f24744474839923a20e2337c93f0cdd131e49f84c688e724fc2394803927e200a360c90f0d8119be482866e91d7242c337460591e61812474c8f10c09239e4768604918b23bc30245b991d216e2461c8e70b7122de47585b8898f230c263480b918a131a239c8b708e50036405800ca4db1e34908c7af03224842935c6bd0423076c10851c18c7e4702934c157036b19140da46518c7e1942933c021060546b62f6863923591f9e32187e6a13b191484e45a18c7616828d2c1e7234946460f2919097d3078c5f4477983ca1de2882c1e52209443635a910ca247079c8914267866e099a932c6cf21f5434e32490d2a17b079c85e474983ca1d22105c1e1041508260f0820888bb10e422e44638872118a3b7c57f0edd046e2c0811a840b0784102420783c2081a101c1e1040508860f1822084d30794134421f83c6087a10ec1e30439169e2bd85a68b4715ec2d144d5887a135222fc43908bd498e055908c88c310e423045358c9214d2240c43b090109c60f2827084d70794135426f83ca09ba136c1e504d914de32485368a67192429945398c9214e229dc6490a751ff632587fc8607079c181430583ce0c12180c1e706010bf60f382fc85ff079c17f509183ce4242902c41b240946de3cc91b686c307941b0515183c6454288fc1e5223d274e14689d2a15f19348575261817a04220e5c64d0395497e23b85d4a4bb132428a525b8086025a2d0c57b0f02168292cc64908ea175292bc43f0965495625e9253817a1452928c5891b99493e45d883b02ea16d42b084909197240446546ed8d561bb2733ce67091d4766058819c9093251c42491d88ca718fc329524d830e4762925c4c9246718d42b3850ea18b190c425894903661f8406d80e30e564312904c645029e06d28e1c55d0eb546660f091c297cf0fd42174b9b839a2e6a2d2cbe70b49463644f842ea2731ee43db868e917b183c31087dc915724dc45e48479156211a4a2c9470c8625143f14883925e220a716c947128a224a5f0c7af081e2be6321913891271ebc321840b0f2e1f8a2d8c7970b62480c716889291ff18ac3d7818d082246342d685ab216916c63d7840b216116964e08be10b4a30dc0c689c111fe2e4c322920918921b7c2f987ff18961ebc208878d0fc625144a48947128623bc85b90b501b6038c2d685b1188a0e1460e9199188e18bc30284bd21863104042856115f1482647f91eb8c9e075247fd209189623fc3ff8c4891ff482462587b50c9a270431f862b0bc61b7c2b1865311fe2404494837d0eb630a4395842123d548be2f79198a413169461b81cd2411480e3d78643240548268f68c488b1b15e42c651ed8f1a1ebc90451bf818a06aa8dec841114116965f389c10b4a2f825bdc78d18952be645c88290922041c084846708d2036c0628c452202310a46ec8cf10511696917922115f248bc31b88dd0bca31042ee8c470b56270416f85a50f0a2dea2d2c5f3030e46b42d28c4301aa20fc062855b128e)))) (q (q (ReplayFast.packedGroup 6 0x1ed496c853b264a07142e387fca5b319342e785c526454ac66248c4702b23104313855d0bb2194436e88fd124a311439a875aa1cf0be43b74b7b98920564620855d188e1764313865111fa2494481883311f622ac5bd807921ce1b74248846708d2311426492b125b1439e41d8b150b4a023c6248159188215746238c430aea035422f8441018a3b2a5bdcb1518920564620855d188e1b745bd8c430aea035422080c51d9e439c7654b7b907631246238159188207540ae85d90aba189c32881830b764c8436e88fd124a18f45bd84c910024c9632687b50c4606f496c4b7b907631246238159188207540ae85d90aba189c32881830b8216ec47b9161188a11a45bd88010c9a23dc46780e50a46147c39584bd26471ff40df8622a64316fc2e88182a5b3466c29d528781c211a4943524f8d6e4462885c8d511f923962da851e88e314fc8844159988e2c542d2883b18921764313865311f2438490c8c1d118e210447b80950af218fc4e789cb0ac607540ae90e5023a163c2c687750ee6442c62180c5088a24d40d786010312062c0c684ef186e0f7c38a8899120e0034400878f08e247bc47281591851442e62485d90c4e194c47c90e11076025490c8c1d03aa0574872811d0b1a10fc2c78771027204cc3268563108223dc8b088cf0bea27344e8863d264215946228b7b21de12dc37386e525b2442c30d81950baa034428b871b249d4b6630b84cb0baa493e8f28800a21718f4311857f2156145c96c87dca1df27344e8847921de442a5bdc7b516f6493a990c83b012a17d44e689d1096612d423c84770dce00ac89c819522154c76915931ca63f10240c89268a63b12dc98dc6d70f4d4c6639893178a4614842da93158c0206ca989c46708ea31143988522a62311d42b8530f887e1632986c6ff0e514c2e034824ea613031492953078c3a1f72982c8d5129a1f9a735c4410c5a39ac2c6530381c6243a980c04f08c14bfe23f9102916f190c0a88797116e253c3f052fd8a3a477c3f052fb85b6095a97cd0e10b1d4bde4558490a5eb05a43cf842106cd4bce2f387710b4e10fc3d28492a5e3187428b52ef842a1e8436a52ed80920262975c79f08421ff2974c0db039520ee41d92e78cc2075a972c8c910894b8646d88e322c2211c3f08603034d4b7e0c89284a4271e3490952d581324b4e00d8140a55323544275275a272188a927c7a90f6a484c62552318ee248c2909c7310fc1435e02480430a25353e287804f08c52a6e28780a9242520ee0eb865f153620ec62080830dba15849578b1521ae353c62180d5018a4b4c7674d4f83ae18dc54d883b1882020c2f486dd06fe30a42b092af039e1ffc625878d1a9e42dc04c806b00ca48148808c37188a1ebc234873109221f848b088b89a9f2a6c41d8c41010617a436e8561255e2c5486b8c470c5e048c92790e1243216342c78c1d087e1dc46a780990036050c7ae824b1e79353e022804700860d343eb85129077075c31b81cf0ffe312c58a8647153627344e885f11076310c06a80c50ab635446a792750b420dfc614816911a2440c3cd87a10d1e44e49548c450e621d1c76952a9899e188c0de8534a4a718c442088c724a523466a886311896119c23a8477188a12fc398851d1da623443a0884121d206140d35253834e18042754d4f9886156c58a80c501aa312c86b8a9b188e048c7428d4f255e494c95484b125a7092c75852a9895643b476787a51da9494e23392d29a9f310c2ad80c51536311c0918e8521ae01e46a784b30972014c37391189a9f156c0628d4f0f1a2a6c2f4817125a920ee0eb86370be2073c3ff864721ae27344e88dfd1076153c62284c908ea432c0de80eb01da494c04984510965494e068802b0a2a14442c087c909f137f642c91ad089a1f3c2878513099a35be02580d090772a6c95490d7162a311c97092af0126312c41d85b515361e341bf8c2902d2048c31785e9139a274496992df0b1e2384870882f12661e9c36b84b1089e494c3d082150baa0dac1b48dfd1ade106c26e525382d244e492981430b02064c2ea86230f364b8e265868ea4a73d843e7877d0d1e132c9298108a5bf024c3b887a525be05a422784ab1bee3d742ea81430f361e840c9868f22724ab2969d0d701262c5454d8c47024618bc625878d0bd2171424f847508ee311439892e30f4a163c46d88cf22c24b4a971cf5d2106050c3a0819321d14b86625883b02e22a6a41dca9b0f1a0dfc61481230c5e15e42f490d7139a27441c38c1d25aa4b6c03c8175107643842c6858f087e1dc496fc4b10dce1b9489c92d70d1e42ac96ec4cb0a1d4b6e31784b3097210fc22786d70dca163489c88e321c2211c49987a70ee24b5c34790ab09961f7428a92d9878e02f40d752d78f360bc43b752d58c86119c23a85b91186311446a894b0e624b4e28e92d18bfe1f828f1d11122c2478c84b523f81b6038c91f52cf8f1a1f82955d0e10b15452695580db22914b360cb81caa597011404c52c980420502963c0430a214a3e015816582ca4a3a962c0b32229452632291490f2e4aac4a580e3118631142339100a557105c9559148a5871c4c3ac52c18f5e2be295fc73b0fcd4af6874852f09a94aee23a8534a5730394790510b8c9a119c2e284750c46311425e910aa56f1ed440052b58092117a959c6dd238d) (q (ReplayFast.packedGroup 6 0x55c96f483b9196253a390c58b090b47a43d34159907e4444467807f91ca06ca03ec83b00fa48bc60e81590c6e2c540e68b93030e17cc33087ff18961e3403f8c4301aa18c4062855b0e4231042f286dd1d9e121408e813b034e210c47387a710061aac10544858b4646bc74291410fa61212390c1591076156c58a80c50ffe19849178c1d0b4a18dc2f986470b420254390811d0276234410584b31006167c76a47218b42168c8d78e8508aa1f4c10584859d7a0c9c747407f82b2198403e857b0c6e20ec2f98647090a04ec03f91a90f8e1f3c289909501a101fe0ac8661107618dc2f9807d1bfa31042b0848502fa4abc0bb813b026a1b742f287ff18961e342bd81cd1726191c4e689d1087e115c390890f186e1eec03f8c450992188c0cd80d10056145423e871b220614cc365874290070c8c747407f8ac211a403f88b9091d1c8662086dd0ac2056431b8647139a274406d80e301f63114880847d08f600ac3749139212a3b3a242c1590cc220ec31b85f300fa37f462086dd0bca15843ff8c4b0f1a2c540e68b93030e168c8d7843f0ee21e9c9988939109a22fc878407f907605640e68b93119e4a1a03ecc4702b218dc41d8b15039a2e4c0c385f30c8e19843ff8c4b0bba01f462180d5018a156c03f811d02fa24dc21f844118822344259407f962a310c06280d5188e17747428129183a01fc3b88783090a310422e84411d9512163c6883b02b22c542d281cd1726061c2f9809521ca4c840b084b918521b5c84b893d0f4d01fe0ac883b01aa2c5462180c50b4a311c7428129183a1e3431781cd1726061c3238ed50b121e947658ecf21ba1aa41a6845d078e0fa404a90e5035630dc0a688410f5e431203ec1590ffe312c3c68c470bba198441d8b150c5e18dc0e68b93030e17cc03e87710f9e01fc08e817d0b1e236c47190e1119e211c49981a70f4e02f436b86dd0a2a3104264923f097231142a7931280ff1dc40ac87ff18961e3462385dd0cc220ec58a862f0b4a07345c98187090a307490c90e112661e9c36e807f188112163e7877102b21ffc625878d188e1774330883b162a18bc2bc85a50c6e07345c981870f0601fc6209229011e118c2878513099a034203fc83b02b217cc04a923f03064c840a684b3036610fc955884a80fb05643ff8c4b0f1a311c2ee866110762c540e68b93030e1c840be807d183a48643bb894121c224cc3d386dd248e0c2418d8c4100a6113c0a4820b02263e5a03ec83b0e4205f408e81590ffe312c3c685dd0cc22c5431785790b4a088c0e68b93030e19140b789cf13960c1c8a48c410ac24abc03f807d239e488492b8485250a212c42688411186069c0a980bf10060e42942c0e1036d495e31781870b1a24dc46d80fb222206da8e7c5790c8a055c84b884b252221328a4c1590ffe312c3c685dd0cc220ec58a862f0af2169431b81cd1726061c32285f3139a274491f890f186e1eec92091491852055c92b9096a293177496d92d726391c860ac8661162a1c8462085610dba452460e81290eee3d828a4c721188205643ff8c4b0f1a1774330857910762c540e68b93030e0c1c9148079239e30a484b884d11ce1e9c0ac85dd0af21ffc625878d107607345c9864502ae2c540c39097109a230c23591490f5a4a144e789cb0ee61dd494583df120e22628e7c83b02b22c540e68b93030e488497b87af186e0fa48e752f7a16a1f8c2da92f712954a2e0ac85dd0ffe312c2bc883b162a07345c9818702ae425c8a4884b109a2104455921b0b12124a914c83b02b22c540e68b93030e19142f98183264205340b08c29212e105c4268d391186253c23487e725163112390c1590ffe312c3c6866110762c542d28637039a2e4c2f989cd13a2025491f890f186e1c849148c1c8e4302541f4924126420d1c38d872109720bd4372868ea677133428b493d90a624f2984d32f25f74354329522ba34e194a878c48f08ce43c2890c0a901a143be3e087fc9893173c25c415990760564890813b245e4c243c0820b0ee22c54624862b0bc6194c47d88e70b4a17bc2bd817d100243bc3258c410dba1e9c91592fb266f1b1c85650ef9892158c877531d88ee42aa877c83b224205f40ac93090b3e1dc458a8c490c56178c32988fb11ce23dc467813b026a18ec2f7857b10021f1c32581d521de4c72984c83b02b2448458a8c490c56178c32988f9023a18ec2f791a9266e310c2ab843f26114ce623a8532a66f20ec0ac85ef0c7646a421f9121162a312431585e30ca623ec45585a5027648bc60e857b235a115c620820b0aba1b74249848f06e601e42338469185231140b086490baa1e8437492faa24320ec0ac863b0bde31242d191af087e1dc42f193371882157436e933122414cde0ac883b245e30741c289c1012a48a641d83732452439299ac6392362168c3b8843f22a94cce2ff84eea663239c4559154a65f061c0d4532da34e1952995c04f08bd4ca630f8514a64f013c992c6b308c54c8e07181b6a5b3189c2ec855108824a72958c06f0441130e97887dc8983130c2608810a4831eec1f487dca38f10743fe46e3810a1b8c8e350f18b6a11a40d98c4501b643c289dc7130eb92dee89d871882b331240ac8c410aba311c31385d90ca223e447e90e1124a2dec08e858d0882310c36e924103aa4ac426488012336) (ReplayFast.packedGroup 6 0xc6c823548194a2292c2208a5c920302b4480547f87ce51f60fa8344a8f718cc2d154798b3e118a6e5c6c30e0e1a3a62bc5dd0b1d31363248647189a315c2a48c4e989b15342af8c4c9abb366c6e582c51ab94d2ea3b945d015a4d2c6e354779b6635f413a8d9a9b8f36cc6be82831b8d452e02786af2295274636482390d562742a3ac335077d51ce0f381e5078551c6056934aa8df1c44347546d80d2025aa35c01501ad4f6e02693daa8d319cc1035467a8a607c2a32c0ad04d1518e3559461809a081aa2fc76105d551766a38d7d050236caa2dc81d10d55166355824928af011c103545585da10aaa29c81f10b9514633d8728a89f092c16f440988122f426c8c411192d139e6be82251b2107ce17284e703e5510e36494429a5735f41128231044650746c88d2b289b01a4a25c6c9043d512607280e1170d232e3cb88caa88f17846785445880a0ffc1fc8baca887087c00f868ea88308641b4440b882e102c5dd44098812334aa1fc40d081e2f42a1ec23f00d250ee367821ea8730174108543780d200aaa1ac39308511c7e38f868ea86702cc3a45431830e18ac0d3542f8c8e19340ea542d866e1f72a15c78d121d50a62f18656a47f176491f54278c8e19340e854258c92192c3a354238d9e2fa2a10c03903d5507e18e83211f4150766e182331af9506e1a2859f06855066019908ea82f01d40378534a82b00e48475413894a4502a08c73b0fc9503e23485450a3d503639a854b0a41502e3b48300a763010c9d8540988ae143a86fc0eb21bd49d631e9274a80f12ac354804908c550162c790d923f9500e08880b1005550062f08656a7ff2b1c8d68ac8a7fb01bc9d353fb8b5216d4328918f03694fe62f286dd26614fde4a6894f11aa469c28e85a90ca14fd67558f7b050a405a9f9c26b04e202b415c53f18ec2453a9f7c0490d5212ac23053ed8e0a1ac414c87289ed30a5c02680d69c771b744c74e2f9c763da41158e2e9c7708941188e3aa74b178c9d28656a7d7249447e53a5a74a23f29f4c63b0c7a446271ac4830dd108be1178235045238d2117c22f1c513dd600980d29ee30d34752c11306093a7e7528f711d3e09e47464f7184fe3dc2752cebf1f3a09dc7f74e919d2209ec1408f749d233a9413a8e90a7cf00440108142a7cb003c00d8142a7c706f405880ee83fb07f43c18344a7c305f404b53df803a007c8f253dd9fb63df413a900ea7b71ac410353d98006097a93fd27f0aba155c521527f9492151c52a4fed8bb249fa1d0d3d907420e547f653d9a0b20e6c7f953d79066240a4a0c3d112814f560628108840b1ad41024f71850a3dc29e9c04d04054f4684a8d6ea79f177469d53cda1aa06aa9e5c70b04d508be1178f64a793091410153c79fae402413c8f78a78b00840a453c3a12a4e2c0684f4d9e9a3e5c1928f2a9e9b0c8c1908f4ca78317741b253bf8d620812958c04b029106be36792b0834b06942fd81aea77b1b143d153bb8c5219429dcc7c70c454ede31485570ca14ed607680eb00554ece02793b18152034a9d7c0ad01a54eb602880550b454eae33f86850e894ea63398744a74f08843ce86cf0ff94e964928758a74717fc28e483b897e1cc4277883b0fc14e862f58633273b46a49ce91aea73f46bc8d48113273b014c0a0539b8c1a183c1e0539988ea14ac25c5397801e034a9cac6fd04414e4e8579393039624fc30f847d0a694e4e2e881670a6a4e46268802a90b317b442c538f8ab60314758538d8cf61ba29c5c04b009e168a9a9c04d26a54e2605480f2a70f180429053858f5e2512934c61d0a1d48a69149268a7071a0c3c45381939e111a93ec19324f94dfe3938516a6fb14ac2b8537b8086034a9bcc53f26ef12fc29053758ab64dce0708104a52b059c94a4f4986223d229b8c7351a354dbe36e8c848f7f1efc3fe536da24a2092882c2af220a0ae29b5d36b26da3f641408e9ca6db09d413b8eaaa6d73dec744827b1ed94da613a8279202d05b6087816ca6cf19f43c45365a0363ae413d8fe6a6c701449b0c6b504154d7e36e921ca6bb014c88c535b8bf2194a9acc7e722da194224dc4ad093617529abc6c70d8a17529aac6270b1d25164a28650a6a71ac4156820aa6a311042c6534f8ed642429a6c01104d94d2e14e8822a693098c34753478ac61952997c5e325f5495e315890b21aa4cba878d2570961438e0ab90f0928b251447b4e6fa1c648620a5c8411cdd05160a5801302894d162ac80c512694d0e3648220a6831e34904c41924114cfe0088098a67b0384487531d927a34e44a784170f2e49ba70cce190b1d46768ce883ea62b013406853138dae46ea97bc0b300554b7e046802a920b02cc48252db8a5615ca424c84911ed4aae9548522a5171da43c45287815a09b292bc0492231491e21e8622a47f189c3285229a31e4262910c0e1020d47a636b875aa39f132428b519da2224c7a8a4c5d3039543c6209919ca1bb10240c888f7222249a2862c70f017209b284bc40d036d37f60cb9224989701341054c47811a024c0154c458dca1b9c3474c438dfe1a3a475c8eb2306111a620c6e7089e12c261bc2ed18531f041df4c1d81c64c542904b938362074258ac0e303652746103800f043d273e45a885e939b1cfc39e868e93971abc230493d830e425a472c1870369234624085d49197))) (q (ReplayFast.packedGroup 6 0x571e2a3875aab8b171431155c381c652aaae0c45729414a663ad92990a4514a629485d4ab7f0f345f6415981c612fc0ac81aaab7b22042ea55bb89ca123aadcc18717d924ce2a989329a7717743bb818702520f5c69d4c6586f20e046324a9f86f20e041c68a9e9b23105c6c855b786e632baadacc7f070a3042ad9c6df0dba301aad6c4412b5956c641988e2ab5f32941be8c06926718b422086dd126556b62ee862d0b1554c60af9530a4bf1e8492f55ab87160de45fe55a981c21064a7455a7a16e060aad2c79f083a43ba22ec6af08b924ce2f28932ab4705840c155a182c2567e04a90e4ab3b45a425b559b8f061df434755998ee21c4c9204be597ca0b52acbc5e50c5a11042c587a5091d560e23a85690be243c425886b32b061f72390c5dd0e4156463c6819108221ebc57c89491296479c47387a7063e0c3c1d152458aa64912466c55b018e23342775155a282564423049338b16238487088bf12664552863c3c10e1e1352788c0f51e2124b686394f501b624b2097c5eb025d56562f884750ad212ca8b4c43b22d1564e2aa8108ab231abc15848cd820a20cc466558f870e56361bf8c5cab1720a408355898cc23c82ac3c829020956162f5938b2a7143c62b484750be243c4a7a55838d5e1a94258558191be162aabfc6d729e955f636b825289df156c063871709dd55ee8898104aaf3036c08245af8b5e2312abbc0db218555d6635926da4da31faab9c7a1042a0da2ab8c6a50dd155be1e594fcaadb12fca5e5455878651541e0556b8f0246baab4c7810e461f72ab3c6dd0aa61d6aa7cc54101d253e2ab2c5af2211558e0269514aac30e1c567555f8c2e14ea33cc6790d021ba2aaec6770cfe1ba2aadd3570dd1526e33f843b0d0a10f4a4d55598152554aaabc2452a4555560b0836aaaa70194077555186d60d8c3cd8302aa9f0784a0d554d894a128c12b924f80aa493aaa5c45f08ba450402486a904ad55262208ac291d3230c47455478ce619ec375554580a20822aa1c7170eb95506028951aaa7f07d41a64f719ee20d12a9ec113060554ee3d0879b214154e62f5812f251a51eaa9bc7172a6b031c75a5533817209c2a98c47922b954be0f081e5055d13c60f382f70d3113b627685f709e154b68b08af8aa57133c311533d8f1a4cf2a94c5270c45549e3828270aa4b11e404684b68a3f038c28f55238d6a0a84a30552186ba0d6c2ea551f8b7a188a9fbc4bf0a7e1cec9fb87e6aa3b11e425c53bb8a7e4eeaa8dc6b10415546613083c0aa2f0f7401555158d6a0822a89c47d0a755446324847522b94c2e9858256928b103c4a2550f83fe0ae228cc5c10a314c2e9858098aa1b10449605311896e4c4425a550b84b20f02a84c4752981541e034809aa54f154422092a70ca1541629b853b08ea15d2a81c64b0f82441c1e05501a2c2480a9c1c673270553fe0f08342a9fb096c1d24aa587020e3455254fb829e4842a22c3fd07ee328aa0fd445283e2f12a7cc73526ed53de007801101dd53d62f88569226553ce3309056a9e3198481947e3923e24848b088c70fc64cce2fc9332a9df1e8423d9102a9db311496fc5f10ad211d425884b900924b7aa75c66120cd53a68889161036e180c57c54e783220fdc1e594aaa9cb3e149b48fe2a9c71e443c68caea9c307d412654df84de19cc10554dd887615f42ea54db8e2e1d62a6cc6292381535e17994d0a9ab3e2481e82791fcd534e75c85891d0153460ad811aa99f40447bf8283205153360af8076a997079c0f18368a993171c2bf830306d1531e808901b0b123ceaa62c47900ed530e20283f9173d507e1fb941ea98312e425994bf8d524462a5ec5790c5a2312a5dc999133600aaa5cc98112fa00aa735c5530dba39aaa5bc78d0e6252d63f391df26ed26ae1a683430ed20c124d4c9a9135600aaa59c78d0f5e1cc497e54438f3e1e6418053518c5a4d42a0fc3f307f22ee2950c1e3288546fe31891bea08f178c9504e6b8bb639aa733c5db1ccd2fb62008bec88171c1482343ff87fe102a9f8c6a710c94f8602293e09fdb0c3c9f8488b8f2e222a61bc6271fd9202e192941e898f107461b4437886e131a239c437101510d621a8472a8f31acca3c50df89a2437a7b4c0ad1ed14f2602393c89bfb02cc13441ef883637f20ecc1d903dd52c63b586830cfa1d143b687fca53b1764313929ca8f717aca3d536386824d8a2d0c5ed0b4152be3d783f915f152b617a91b6a94b1cc49d187e4a92b04a4a524895874622548f38d3912925252a55d1b5036d4e4629c853708fa4e42a54d1c10aba23f4492875ca2bb15ec8ae45458a8a11a428e52bd8c4602d495e515f8f3e457aa53c1970c9a1eec31e8622a94b189c2ec9308a81f12fca074fb59f6a0c7c83983231f393ed67da831b20e5528e33f86770dd520ee2a0883aa46710e421e9232a94317ac31991a8a93f05e42ea5497812a525a9c2c78d270952767a6830b1e65526e3a1853aa93309141035497887210ec2fa84b6a92b0644a49c4110fc652462db81b4a91f07a474f82831d210ed61da8622835b211c0d6548d8c9615f421d94878f3e521a991c411264508be1178e4f1f06089c7df548b8c4e4f3491f522d848e48b2a44c24728c5521e0b085d4a90b0f440c681a8a90705a41b5504785261ca27cfd04706160c247cf50479f2a) (q (ReplayFast.packedGroup 6 0x178c36e91c112361e9ab68c0472d9f1aac10456cd8b0215ec0a456cb8ed20bfaaa2c3412a895b260598270ad8f486409488e3108e0692b5ec01101e54fd69fa96bc892316b42da8490a8eb065c3e091b3258a0f029d3c33b28e9059e9d393fd02ce072a0b8c5e70b6a05c424840578bda015a824c70d04dd3e867d08f97063641227d0c30906163e82b62d42922da52bab61c8cf22c21fa2b60c20f05ad5afe299853708fa03ba9fad6bf1d6a0a049fa56bf85060a1475556bd9f0a3a2414393f491a31bf446856bb8e1a09aa03fc8cf222201fa866c56521994aa686580db2551485e31485590ca9147648f8929119e469c32a86570bee16a428e520ba41652ba46ec4bf0a86039429088dd242d5ae60888140ad37100c93752d1812a53d28efc79f0ff91fa629185210b664b420d9c54d262e23dcb4d81b28a4b06e40db85b50b6e1804301852523be1fa2b5bc01300220eac14a826f0d060c0ab5ac02f0d261394b59c48b088d5ac614c951aa65b4cb444556af8ac615846794941831a25028dac3fd02ae061c8da56ad8e0a4642493c62b124d5aae034823f043d5aa63158652ad4f05ac1b356a583220fdc0db54e9880a53a2b51d6a308220fdc68156a3999a10146735317919e444498b41b38caa195c2fb81b28a3f4a0c47b851ea83f5114a0f53558bb24d52b33c1992ccd59762ec965ca1cf1e6c87353518bb64d42a99c70f2a654cd62f29334ad43153c3ad54058c5e50129e1c57b27851b8e2f286e2a6631794998569f8b661fa2b4ac4cb0e21524e0c8916122221ebca49569388321cccb4951cb8c96472a83bd07920ee1d3483a52a9820a02f4b2a50b582ae42d228fc0e30a9a5a5432b85fb0bee16a40db92a90a3d5a7605995c8836716b40d9569b8bf619520d9c0e30366148260ec0e30a9a5a5432a83f111ee1ff488888cf0e563072b4cc24105b9388e2028e22ad2f157ca0056958a9a195494188f6ad2723dca48d11122c21f943f3860329215a461d3836a89e30be4278568f8b0215fc18054a58fce16cca52568d88f614d2b45d0e90e85544e2649512ac8b1574b2250b58f2e42d2996d32d129d4a0e467911101c606e40db85b525055a2619a8256ad0f0474ad0558fab1e5a165518373155d5a0e888909695570e041c68aaaab6b1dc4ada56818d961e8ab34cc5503ea30528e3c79f29961ed420e91c7077e0f0417c836b0e1659a2b3ed5ff0efa59f2b3fc5f524b159f634787832bfd491e2be9246acf705f412a5679972e1adcad08462acef158c32b56758d9a1d12b39c5bb0b0259c6b36802aacdf145c28984c90ae519de33b86890f1159b604495a2acd715fc3c456698d9e4994855868f09921f743598516accf0bdca6854ff83ce53fab32c08b21c9598e2648536acc31c9c3ee509f8bea427a983c5130a2a167c983565f871a2ab2b2ec6270b15596e2c0857f0609571626495c50a7559663d487dc97d719245f5445988b2168a98cc0e32631595e07084190e660b52b29c5cf00ed3076b29854d18394c5e0719316a567020c959565589921594b2685150e564b0ab29c5b50a4559460428e4ea12f064484b564f810a1242b26c4c90aca4ce28e5c4c90e7e472ab25c0792b4559260db82d510f6213a8e5c68f21e6472a03fc0e300fd425e0709096a61318ac984564785ee046a424c8490ca1589e1e98cd0a9531b74a545431ac4e252297dc62b25f650c2242c4850b1d59162a58cee81cf039c40856438eee24cab20c5c902be4722b1fc47b0ba939be7379098a60b1cc49829108ac7b4d5c375563b80a612ca9fbc62927ed58e6af58c0cac6f31e41e88ccc8e731ce4408563587a601f2b19c73116ad58c63d3831f064a06a2b17c1230b1d58b605e81a4ac57103464b55d3802a009c0a0553f87da54fa9fdc48f081a4feaa5ec3d32ba5136e26d94bcac5346bc2d385ed2281589e8f383a48cf319e446b56258d5e4462b11d623151e0e145515623870e0e3c5f8562186fe2fdab0fc0330d3a07c2b0ec1132c3701440a456198d3a07b28e3c79f238d51e60299478ac2f084c03b5615879610bab09c38d14c958461bc838d14cd131e3cf84c6ac1f2cfcb06c4411675582e2ae8656ac13193c40056078e56470e36e91c2ac0b168c94691aeab2f1544acb5603a3de2002915d22b114d58061fb840516a157fe96b90ab0fb95526aa48abeabfb0e041c5838d1511535e09994d6a6b7178c9ad4b2386f20e0459155fb8bea04ec02b535b913e229c8b091a726b557e60f381e306d957de1eb9256a88b1014a2255f5a7d61d6aaf9c785025d57c63bd90e6ab3356643ab55ef84265312af6c0db219557ae36f875aabd3079c0f283baa3ff1e148ff55e787b2574aadac7a70f1a56d2af2c419036d578e35786ad235157861be8c00a477151c23480e92531236602581428367236442981b2898f107426382ed247643baaefc55d0a96335a641c6dd1905577639a82d48eff1dfc96b55db80ca00aaaecc38b06f22bf2aebc42f237a06aaaeac0c5088224da9add35b15f1535e0cc94d6aba718c406481aaa8d30134056829728d209b2abdd57b036d57460c88894aa9f079caa7532383224c8aae7ca6303ea2982ae6c4e514dd4a6639a9298ab97030c0d554e781c6539aae4c06f01dd11569c580d280af115485b938b275a015a8dad1b50369) (ReplayFast.packedGroup 6 0x2e3623485470e624e8c9674a998efa4b5a54ac7af2ba1298ebdb8b8d00fa298c90783811532073c0f78a94971b1e343ef807d08062e34b4d894d129e25440e6887b1a7222a45719657212e5794217838104b22c4c0c283c72f762c3a5c6c1cd0b4a01f4201878d0c6e5f045c887332f725a6c5ca8949129625341c095a121c2239c4928b8d023a04f45cc85dd0c5e163c3d29598af831e34bdfc1872f7b579442989512d355eee3dd9454af731584bd857b7871a01f2bdac66120395ece3d783cd23e15ec6201935eaf5f187c28757ad8f360be41b35683ad0620fabced79d242d5eae062921721aa06928c6d49323195e962a797a4af53031488954a5a2c2233c398854f29495e9e0629372af4b1014bd145afa96616bc4a457a38e621fa4bd0c0e30a4947c68f887e4a683214c4a8888aa557061c9a051c588d21cc407192ab1629179e2f391c49cab4eb49b048d19caa2342bcfc12301064d44ad8d5b127a95e560c380e12f295e7686a91be877b0ef41e256e58ed25b9219ec60d0e21081619e8204a343039416b4175a34205d2916d22d06895e6e33e87a106060d9a96ac04525a95e66054908c909318ac0c38848af2f1e6417f56b3806a5acabcac0c52af55bbe20996eeaf273eec77f82bd1fb15e460128029033a491a0acc63102b15e3e39d88dcadf70c3cb7d578d838e02c4bc5d6bf01e95bde28080d4a30b013c8c256698bde46a28b1c03f22c5526608696f6a8bf006406848b5821a517a410c8b51042021a70cc0472931345e02489ca99c7031c5b54cbb818e030c5374c5584e6035260ac33d26c12f5e5b78ad99a2e2f5c56c8d151a76322c31785dd030e0de41c58cbb182a5e2c1e383d9079a3154b348ce305da51fc1a18771023a3864942578b9a2e56e45eb4ad9871a2b6491783811915345e68b838d15b1345e5b781cd1a2e242c48188a92f1a10bc1c08c8b06f20fd4bc58cbaaf1b0f5c645978d06f232eabc6c3cd2f1707bc67157898c9e05bc0eb5787827a04babc2c40529214f36315818d07a6030c9e686548fd3214c4a8884f11aa038c39887e8a3a3579485991d0939f273c0ec578380de03cab16c11d2c595e060eb81d502ba4b32910d2950ba920b62b0922101c220a44169111115612440dc577fab5220a4910454988d21524291529f8e764a7abbec7af0fc95dee2c09258aef336bc1a98d8ea5af1edc96b57778c565dd6061975eaee7048c2c65771a68e540447b562f8c5e58babb7c1230bbe5012bb6c04301325dae00c80d2a5f718bc09181a6a5e7487c0d24e65a7ca4b2a35dc0e5020d05c6979811d02ea1e940b846958c76188a073c7a72cba1aec34a80e68e7317643158e6525f6163401d80a30d3e1ce2ae2c63d2b895da60478182abcb0384af2576787760f040cc940aaecb04748fe57638f5e480cbb0c40f1292479ca7e575fa7ae1952889d28522264dca0acc187018a150c0ac528588024a12baec40327ed5d6e2b894c0aeb3173c25944c38c7a1c9c261537f8c7a4dfa9d9c50127655d5e2958746aeab1ffca7a8746ac7b1aacb1e55458d6a5512ba9c33523495d460f381e306c55ace34a96b2ae9f065c3e0841f07815d3633482109f9f3fec15e8fceae971e343f357498c72113428757478e6a0b5aba2c571235a15caba1c0ab01a55d061859052ae7f007401180f2ae7b079c0f283c4ae772e8c2208ba8ae7315fc181529981ca4a62b9bc9e506e627f2b9ac0b501e55cce20083fb07ea2eb2b98d01f20461d3481054878c96521ab97c7f30ba95cb613f8f6c890312740358480aceb17548749674ae5705840ae8422ac83056cb205529838e54a25c8d20b17215666acc87a6ac9703148fe8103023a592ab94c5610dba40b2b93d7272137426c832874d20cd5c9e834906f0ea641c29b4cf7b26d23f62b92c86924855c8e06a863d21295c8618783231f155c7e1239198ae3b022c048951980564564a8c52438c5e490ab8dc54f262d5c6631e872724810e660e280f483e70e64435825f0006002c0f94399a24a220c1cc517d806650e48be908ea1030a7c9e44fa7a1023eac34d8fa6a1031a8c34e9080ae2f233c8b091090b661f82b8ac241289522563d7819108222252b89c149030553f60c683d329f95c463c6969aa45748ac21752ada55a1a3ab31c5672cc5582e03a821ea54b178c95294ae8bc317842ae875d1252469cb05414782ee043c0a3570f8fea36d28a4d1490ff95c36202949123195c2e2e485bb03055c2685b9604ae0f0334067802a91d710cc4755635879a58d2b82c7f50e8d134e26987110c4202eaa37c57d0afe185c30c946eae0709cc39442d984e60b62b80c28311e55bfe37d825e9d3f1aac40242a7854e0b7a748c0190022025a743ce9f1d220a1c13e8e86adfb1d943b5834aadf71d8417456f98d2e07c2b7bc3532da55bd611281f0a7634ecc9d884b2ade7198483c56f182d2477c31081caaddf03a40ab81b8addb17d48b4802b011612cab75c06527112f8e1fa8be2add309e48b8412b821a04aab73c477096d5b9619c9090adc7133c29d56e18036008407953058a824c12a5bc541296d06b60d688e2adbf04440ce56dd8e625b0ab6dc6270c5218ac5b556d985621f7486087b904e15b5e90b93d7a7ae0412b6ac7c117d613242e385150a5643bab69cb1910fe50e433482e89237))))) (q (q (q (ReplayFast.packedGroup 6 0x247caf5875b12ea1b5ca4b49c9870225ea2b7c1cd0add256e1bc8a0688630d9447280e708623f2c4cd85ed0a965b144d18439002e15f4014843b004a007c31d85a323521e141bc8141290e52e2218c8e5002e00a4012801f0c4e3f2c95289a30f6a10c41bc94b888631e7c0738627183a10c44b846078bea521a2b6c439087a28049bf89c887e70fcc303436f8f5e0fe439891f086cb039c472856d0c7610e44ad85ef245e46a43b883650bc6152c1b7837914861b744ff8a4d2d8a292a521c3790f4e0e043c689ef149a27721b7c0170052009400f8931127645848d394af1216268c4bd8a4d06de52e21b2c56d12b648bc4728365070227aa4adc8e506ca15b44ad838d12d5256e07385e30a96195c47c884112b604741c689550c56468a4adc38d0c7610e42d387850702256a2b6c3651c46239407388010e6a49fc2b6955d14861b749d59082948749fc2b68a49148e290c91f88f7119e039c9bb83930d0a009433f801f04e21d141fa94f91f9e41e44da84210441388e1b2863d0872005c21e80250ae6388a898c0e31e393f2e1e6918912150d963ff83649d9710e400b802928f6528469ac785028126de1c689548adf26dc4d189bf079a0fdcae1436591ca1a1433f87412aba039c69a8647087a18dc2be80e72aba1a1433f87411f96188c0c289a3079a292c36e85e501ce151c4d186372aba10e400b843d004a42743eb87d3294229741b289ef07da03441fe8517018615bca408ecaa13b19848324fcb9a6a268c1e687cb0f921984b934d358e6234d42a386dd0cc2420a69ac3f92416263a52ac3f52add29362be843b0bde521a472c0e71a6a28f44728a410a9a50a447b91611f41239669a8a3d0bc6039c2a688e5138a2954328890310663f2c52689669f9723944e280e71a6a28f42f1854d14aa194447d88ab242a28ac2be843b0bea3f2a69ac7ff1a693f2ea43837d13f925163c687af0bc625127d0c7af24253d36a3d936329413a1e32781d29aab1084b7848e59a6a1ffc69a80e70a9e28f44c58d5512ce23947438eed8dae1b74a4b8a2a9d0f27f43c885e30c56194447d88e711f221049e6807d031a0e4c34496310f4e27943b881f507da3dc2472c0e70a9e1a142be843b004a19fc00f94870bea03cc3a288e49aab5e2451e4d3581ce153c52087af0e624b3c4a791a71a6a50a451e4d3581ce290439887af259e25344928d3514562524342867f0e82190400b8025131606347438a3101a612fc06286311aaa2312743c439002e10f401286350ad6388e288850f0e4e034269ac6dd2d41295e1e889e494ab18ac4c54a538c9e075a526c0810d75291677b8eed057e3c8251ac5d9254d265e07187af0a9e265a50bd49d061e3d32501cf1b1f960af47fa49e9a91e3a1a4eacfa1063e5c82472c73511c926de0c8818d12e1265e4298951109e235439884112d3e148a4b4c8412345254e1fc873891cb15cc95c47398f5e5042303c191245116d63dd89c681cf039c4b4838d1469039e4cb85b514ae1e3407389b7030e5ef451a40e781ce073452a45b5887615f40738a550be6521c50183791469039e51a89970afa10ec48588f711f223ec888916121c222ac0738a17295e295c32583791406521c2f785f514a629143da8607136e5e44898863d0b6a565c52646078f6a10c6342867f0e8a4baa0a9c0f32409039e51a8997121623e487088f72222254c21887bb0c0e271c4db8187213a280c0b089d513d20fa491782ed23de294c69a8a57080a53a4711978511ca1eac3d6815502a61ce451a890b11ee44440c3909d14060bb447d88e711f243842f189530862047409383470ee2039a4eaca35087234ecafb8a53023a17bc2d149c78c9a065c9234607946a265c48588f921c2210447b91110c7a18ec5268a53243227a4303811d138e26dc0f783791405271e1f48a35030e4274af38a0313aa0bb41a181f50716271a303c997121623e4870863b14a648644f4864f0c7a29349ba860726a229142fa94dd03aa1a24012867f003e07bc3d1841f01e65e02ae8c78d2ee156661e8818d0c5655ce99781a8a93b3d34186949ca9bf0924b684e2d9c5a20fa9bac15d02c226dc5018413132e0534472884f105e03149ba53f78c32184c2ea53d7a7ae19429d1c3d32b954e5e39a8d02a5d306149745343853e081296bc63b23514a663cf88008407014419d8202a2db0a5419783ab29bd42c60e29552a14b0a3470c4c5981b64292628c3d1216204a490d4c3f8ac64f3261ac0a9272e4e22617c149001e5af2615c8c909d530963d78af922da4d1a5cdd4b106012e56126934304ad2e3e31e8bea953b1cc4b8b4a97882a4fda1feca6307f9275e234929887fb0ff44eb807d039a0e3454b43fd953a275c0e78a6300fa2c441c08c1b245e30c42ee81870c6e1ffc61a83fd2f4a483c3c68c2f184e2e3c39997852e9624c448f894f2b3234e436e81b72bda30aa5c7cb11185a2b662ad9794953b275c5c78a6386f201f24ecd1612d350ff61fe84051869275e53187ff16422a7403e8381184a17cc31b8b9b245e316431785dd00fa16940b089d713b2061c070928517da212c42783c72c6a2104870882f187e592c3dd82ed15b22e540d0858f0ee255ccaff4b95830e4a14427882f109621049b981a70ac20474ad08c50953b01f41c68a9c972312e425a845122d1) (q (ReplayFast.packedGroup 6 0x7542f980050306172403693e301de02d4a4e4005a9460714a7b8399000a02cc05880b5293a1864a6994552d9900160e281cf02ee528c0ea85f322a20e64a6e813d000a171ca6991cd085500160e280ef00e2528c0e781d50be605bc16e824b05b653dc1cc86490baa4d5c002860b0cb218d487f853329821fec37c8942800b1e2c18380ef00e2016400f801d07260b74123824b04460b6c13991510dae53dc1f880db0a4e1fcc348842b2a7607f49208a99069e536c374868f0ee20edc299848329821bcc0c2872b09ae1b0400294f88ff300cc0f581f3a8a6021a002c1f30ff20014172881d10d6097c00180871032206c58c8857287207ac7b3481d901a2074a1c808700663d9a002c0050016021ca2d825e8ff3221c407881f10da4f6404341f390f21fe47188e3d03e608443328863223a0b9a3fcc7f910c60844713869d03e521e672b8e371c561a7438c8211101a2452360c6630cd21b04a7c88791cae38ac38c912703d921e60f982e71c622224437c8150e311b06a7c886f0cc6097c47682d710f2239c36085a90f4d21be334866310d621bc8928883102a50641738f9291db000c00580871032206cb69885711da50647c9c7191f2553e6b2482d510f221ec473894d0fce2f7c2ee87a6a9bb03bc038801f003a006c16e824b05b653dc32481492d9a440c319935729ba1fcc860953b08555376856915b2b29536e00f801d0c3a133c34786a70fb9149e32485270ace15a41da80d31285534e30b85c5038a0754a648398a94707140e781d50be60b7412382db0732108c214972b2946171430b94c98fea52963308532a9471e7c324948724b24d5c038957101de02a405982b6a93b0754324865b0c461eec3da8428a17342e421147f9a23a23b417386650e310ede32496bf0d86188c87487f8876b0edc1da516f8f3645baa4dc1130285525ea698eae9853065c614548f88823b32a44c0a90a565e0aa3ac41f28e929260208a48a16302cc8584e8783623a1aa40c5df2ee5504634e96e8946b18a451a51898b024622225c6a3089545b69d5916c916b0c6445a540f8bbe58ba9edc3272e01458e34f9162a7570cbcb5b51318f8644c285dc16b21754dfea4d80e6a6eb0a84a445319855a4f6a919d23301cd472e39e91caa60f18f4b3e52b38bca4aca34cd7510d314afe31b9582a57318ec98352a78afa59ca242c5dd090949fe02a9678a48f156ca6d52298ab6550a90ad54d2a95482e0cd9502a3131724a6451318f3657c2873d5fd2c4542ee04695eea0f318ccac24d91880a36427b2c33b00a20502225c041089521a643491be9da31d6c9f5923e9c471564b6b4d3b830e2a5e2ad97a894bf0f64ae54a5d8086448252cc7c321cd29460218596949f05cc0434a4b8df624668c1891894931a8c9c081d8948f1a7484744598c721162521d0bb045a08ac7274a23944608941168f8294473d941198fbe942b413c1868f6093cf1a74a0c49c79d2a3adc1658e7892db3f0481d82cb1e0d257e1ec842e92b7229c8d3934692af469cb4b40c18c5e030409381a686cb06c40e741538a9e4c6207cc3791301039e0a980f906ca25b407381b10ffe267c0e9895b23de29344f58d3b14b1039e342867f0e8225b41b280f901ce255c3988a5f0cc2039c07c836512da1a1433f874112ae1cc40d8895f2aba292c2a386dd01f206c40738025003e03c489849578362271c52f866112ae257c52549c78f1a101495f894f1a725e824b6c36501f206c407386850cfe28f43ff8a410e821cc433089571456257e2b781ce92af120c2a386dd2aba420a2a4d1ef149a279490c8a388a3f030c082436581f2039c0d9c7350365054e1b28a1301f2039c0a98a210a9a147a0a9ca130362073c2be843b0be65e94511948706f227da07cc36501f215244b1838d142503e607c8025003e054c2a48957071a0de44af454981f207342a480f912da28f4012801f06f2054c503496d81f215241b281cd1441234e469894b17191d2e8d483410b45152607c83650e96284c2a4838d12c5152607c874b06ca039c509896d1446260c48588f7119e15f421d837913ee521c2fa8a1501ce009400f80f301ca15246aa49ad8dba28524b6c96d13051d2e3a589a98c7616d24b6c78d121623dc8b0873b08061f9a3a5c74b0bc6039c21e857d294e25b4518898b147229049dd878d11f2438490c89e503de2a5c4fe496d887a15f4a53874b01ce26a44b6878d2eba039a4d4c43d0afa529c2f18a5d14a2268c9dd88f921c248644f781ef06f2282a4abc95712cd1d2e3e089c7087a15f4a53863b0e9628c44b6c993149e242c47c90e12432279c0f7896c8e971f0420f81970d0a19fc3a587452291255e1bf838d13f91d2e07385e32776240c41988f7119e10f42be94a70c9e036ca07874b214e263a3a5c5710ade075a07cc1d506ca26b407380170d0a00a4012867f003e26c41bc838d070226a44ab89a723de26fc07c874b0e7603943308a018a9e3c824ffc54f2f4526de0c381b68fd3153c3f4496b818e3b4228fc4010a3d1526395854891cb23dca14456f8bea10e421d84b109660254a514431817a4bea1b2c36511ca039c21889b70ade0e34907896b14be17d4a46895a8adf26dc1c6856e92db0de4500456fa41e15bc3ff896c8adf483c3ff856e936f267c4db854f0ffe268c1fc94a50e62) (ReplayFast.packedGroup 6 0x36ac36781e30afe15f433286ff0d1e1a94356912e8ccb00046c682a71b5650f46938231006600f46cf866903d23d5c6d481eb00fa217415b881f2d32369c3a98da52912356402d86dd0cca1fe2350c6ff0e89198e0008d8d054e36aca1e8d27046200cc367803d1b3e19a40f4861b0c3215fc2c087470e8a1fd437f8da107823d5c21681eb10b6223c0f8807d060a0adc1a7839102de05cc33142a785ba1cac0008d8d0c2e171411f82411b4e1d443a68da51b521a8429d82a68d4318642e381fd0cc20cce3fe8800854f17142dd86610ae215cc27f84b683e3368421685c70b9236741b3839506a2325a01ecd991f2636640f880011b1a17242dd8d43054e349c6098da70d4235940c1817301f635640fe91f1066600f28f8cda10c32171c2e48d9d06ce0d449fe8ab908062aba350c6a11b4d453e029814298270a9c6938d431b3200046c68857a2a203ec6ac42a79b3200046c68069047e0a9c119944b1b4d0a9e6cc80011b1a08fca1e8d4303c6185c2bd860910ae35948f88da70d92501c153946f1b46145c6d486a709ca453c60951f1800236346cc943d1b5608fc3a682a71b51453e2c48dac951307143fe46a1867e00f20f8cd9903e2349c0008d8d0d4208fca2641f183e2359433480011b1a17242dd8079046205cc0c18a890fa644bc1208d98a25f36b460fc7a51b4d07c62bd85811fb2350c0a4804500a6349c07d8d590fae368c35186691a8600e411881f110ba460c0008d8d03d2185c3048da90a2e0a1427296b5183e369c8a882b28cd30c6c19186691b3d3f6602596cc9f270a9416d40018002185c2e28d9903fa3564165912f1b55218e12582dc90af15ec2c080451f251f6e07d8d5903fa3662350cda70f4a19a63e98dac8ccb293c0b786639e66359201ec7a51b590006112820d0af6171c2e4836b0cd200044318857007a1a8c34e86a11b4636a46d6914b1a86508414087db1b3d00f6000886310ae171c2e4820d06d619a4b7a802d006600f46938fd91ac900062e385c9041a0dac3348da106ae08942bd866510fe2154000926b0422369c33196f5008200cc6d194071a4d0006112857b00020174b7a96f91a4e1a8c6d394071b4519a6183830b2d1e3672332c6690cca3662334d1f11b3e36841ab85c70b9208341b5866927b236748a783f51b3231741f682daa7b3171c2e4820d06d615fc2c0830506020f9c16d8d988ccb47c46cf8da106ae171c2e4820d06d608942bf85810422000400486651b3a0c1418083e705b519966d083570b8e1724106836b044a15ecb7d82e905ca36b433283f52dea3174655885b067e223c6b2839102462cda8f8cda106ae171c2e4820d06d6089430d86190afe16041e3831b07820c146ce839505ca0b9c004974ca39b010c2be85810152576a897c7f50e8e447629a90ff8cc220027ecc57b0b023e4e0be81429eaf0a0c13a8da89e6715ec2c088d89caf35ac0b98d2e9c7b16eca8f48eda932206220ec41d11da3a7413e8eaa91db0a1c13f8fd8883b3ad47f1827b202d07f60e281fd08560d3c20e86c184e60b6a20ec6c10af607140fe842b08520e6400281cf03aa19847ab865b0be60b6c16e841d09921eec1f5872717d6430428793e328f259b220ec1c503fa10ac0e782dd000a0e640ea86611eae53dca9c817d11ae04f408e82db02c253bc2bd84290cb617cc686864907e2036c3dd913121420fac86087810d1e133c71e8f330c461cac3c58185083a0e044768b3316562ca42ad97b091db23b43f38949129e210469c89b723fa2e92476d0b11a762eaa20ec3f111da10745aa8b5d0aa64d7a20ec3f1083a1f9c4a6894f124a34e44db956717911076214839307e2395c20e486d86465d02360c1c503fa0e6400281cf03aa198432d886d0d81320610083448d8310a42158a591eae17cc686881d29ee19241f880db0f760ff416e83eb1f26430401180b3016202d4391872705464284a2a86231c7a4464367814904a60edc03c86c1216231dcbdc8c808d831b0487f8b330ab65dfa87fc187136e212c4278841105e592a436c1c503fa10ac21481d5039e17cc00287bb0fa61f3c1fe82dd1f2602a405980b110da44341e14e5795b22f420fec1c503aa198432d81cf0be60e643f98e5703f910766538ccb083a33f285ec73323e142c65eb8cfc9f272074a7b95532b92568c12981f502913d5e43c82dc9e671754311807127c5395e3248617225d37c62728df09c7b14ccbc6852c83fb1fd4bc683990fde14b43fa81c50cc214cc30b81fc9c6f19c4339874289c7138c6f94e3181525722686c01f004a03ba4a1c3b7074e285a436c2db038a0adcb4e886c91db33b45a98ad9178d221e8c7909690f317d404a913290db0b7416d8005056e42c4129481b8ab6158c686480bab722eaa296c6490b8a14b431143b7876e202c79683231ead001616d800507d6206a40ec01b004203ba0fec1fd09a203ba40dc1c5073210a440d81d5103a1714a64481d838a0e64a7b915105ba092c002881b03aa42e421484230c92073cb9585f306d21754ad1811300e20cc485e93e3029218cc311481b838a10a41cc861709a203bc0ea81fd80da01c432f81fc8ff719842ba43298e861be419446c18af65cec5d185551be1196635387888a4f59bc2ba43b790160c6c18f8f3283fb1924b97400585ba092c1cc81c5039e))) (q (ReplayFast.packedGroup 6 0x59861c68ad6936f10143c68b6b01c249c44db564b830e0f5c5f654af99c20fd4b25842f113e45843ff94af1a29592e1e68b6aa53f4a7c7275465a8ca4fd22d7cfa1097e16ba6b2c63517d514b603885c50c4614b4b9a49cf939e112a6a1cd651a8629aab24d621203558c6794832b1f1158be7ef8f8104ea404ab15c32d2019588e72482751c81588613a83271e6d586e2df85c10da957fe3dd83c2a9cb3f84759827b20293f768088eaf04f63f729b4c43b087a14cc0734f6da6d253947c2827d1ed953969b4828329c9454e1799152abfb1eecb5d534da69a081aafbc7bb05ea1df4b7e876eaa93552455e556d9ab20084008863b273a169c2f689caa8d70054013814329fd400e011946a9b371904ab646778d6a082411e81e10cee4e0c886894722de0da26a3cd47063a0c348014d479e760c2479c46959b66351c13d8d9a8d1715ec34a42fb8d161e6c01582fb0edd527e0bf96cd293d57c600d800f029106b60d69218abdf012c0268a16abdb17bcaed55e78aa6110427654318f5e096c20794312405576e31d95cba2d6572a2d3c63b0b4d573e79c830f1e894eae740827f1e81499e93393ab0415572e72a91a8ab8718ac997559782320672867c6ff219d512ea259597050a5cb2acbce8904f23a72ab5d56b1ef95616010801301a1560e31d8056aadf524c41f532fa65e06aaab5d02104f23f6a9e2c011278919b6056866caabb0c3c6bf52678ce619d4137d26704dd451e3559146aa9b1ad4625554ba23e03641345199847a4662aa1c2791e8154e606196c6aa3f1aac375440d881a463a25dc3df09765bfaa81c0db04b20b4a10ec3630d9e0872a7cc5630eb91ef63de87650ff953763a38e3721e1536e39a88dc9eeb00847ba50d381d6434a8abc67d22ad534eb49890aa9931eeca51c63d2cc1087610e821f0f3e5a9a8c7c0e1032206dc8c79428a93b057cb3254998e4e18f4b37529f84623e0a49ec0e5253d21a6434893ca8b718e499d4c2fadc230baa29c771087e130a93bc62b14be257cbbb818501b649daa28c18302ba0752a25cf851fc609dc75a54398dba15843ad542196e60f3467249198d3624647ab5409828a526c1a2426b84da4314135819b0c454f660c393c0a5a75ccc969840708262eea969d62b175d482e135920b04d94b2695e81caa5274a4c806830b1f114a4e191830f1ef147c6754830f1d7144be31d956a8b671e2c2d99292a23b1ddc49750f9a94243e40974c29883e30a2847c0650a5637c27c9c3372a293d5e34d803b088d37c605980f29bcf379c5458a8e9bcf2a2cb104dad8d620a8c70c84ff054644f45cb8247097108d634b8235211d36ae33894509b5318f428a4da78c7249726d2c6ab048e1baa6d1c63d0a2136869ce81449b3f187430694089b3b17ac9ce4d99a242003c9c44d8d801e4b4a6bcc21506d5359609481211599356600892c89a9f1bf41b649418bba25026a1c12516b1349e35486a72351310e0728efe910f221c485495b92b610ba60fd1112509304e5a683f715e52a4657081cd1615293e037939492d325a44504a239122227a4e8c0bd0a9e04124bfc5812e7123b62b384c91a9e497242bc31f063a24ba133c2671be237e241bc1c503a920962e385c906cd207e3e7834c9033129495a46698cd237fa3edcd731c0616246f946698f4a380a332c6170af61824927913d09461452271c1e50afe15f438286b10d1d13861278a2313810d463d28de084cf138427142059b260afc6f341f1838a074a0edc1c50851028e41b812a80d3120c377400180023662018c57b0b02586a000c0011af215fc2c080691a4e00c4150829f1a86367c05181f503b60c0c3ed81f083b701a469380011af200c41508d43053e186c30c87db0781028e0008d7900620a8c14f86190c121f740348d27000235e401882a11a860a7c6cf82730b9216ecaa28d6503060c740d0817314ca573c11582371b1a215c6d3403180d2349c0008d790b9216ec0ed93631aca00c410295231b3e350c0d0818302e6028c530403180d2349c0008d7903b64d8c6b28031044608e41238d8d1b4e017435e83511b46122c5278819163208441a7835304ce36721a8c05d000235e49b18d65006215ec89e916b09060c1c19b8a4f11da36720edc0011af236b40ed8351000235e40288dad040e1aac60f41db80d235940008d790b9216ec0c181db06a3091c60f41db80d2349c0b980011af215ec5cb8da30b122a44051c22b046e36344e88da680d300046bc866500d200046bc8047048a076c0fe8da11aca07848e68d430c3618642e385c9053e367c1e081a10146545419b8d9d06ce0d441ca8b34814700040518d7883b700046bc806900ca09149f04069800235e412280692a8a36b40ed9459183d076e0008d79048a01a4aa280a38c32182414f82a30fb901a66ac80011af2011c12281e10c36185c2be857b0b02171c2e48d650cd209cc150829f0546350c05d8d9f1b52028c01b81a1005601640348d8d03b61ab4a8a833706d236741a9810d15fa25fc006822d104a369c065940709ca368a356c6190c121f72334c0011af2199670c94590d6a44ba331c0492c491966241809c807b1b0c01e42a78afe15ec32c40018002366201ec57f0afa1a9462140018cc60a9c6d5803d1b3e185c2e28001085a36840fe87f5223900060008d8d054e) (q (ReplayFast.packedGroup 6 0x16bc0c38ac30b56155cbd44ac3ab720f341eb8ce92c0632422d9d1ef0b6528760c683cd035506d62d78a1d1a0e1e340da81cd179a28de0c38851883221420daca1d1a0e34142d585570bc64edc47b890322c220cc0da8bcd11162f846558ccf18b2481250ec7ff0b5e34142d585570bc64edc4818833143a031408280db01ca33fc51b8ccf156f107cbc04a3782ba178c9db88f9108218ac51c8a37031a30fc9a291bf00fa04741e383d118f62aa4655879106fa30340fa959f26360d32554c7b508424bac54c923c943b178c9db89031066155cbd38bcc8b5f16bc1bc8a1c9507153cb794a1d95ba16bc50e8ab718822b0c56f8aa915052b7e3ff97c115bd31063ff920f15bd30c63308f3c95bb16bc1bc85af15ba287455b8aa903a52b7650e8add18622b0a50ec38d0b5d16ce1c08c908b5f2b342d7837f195516be56685af0b661ffc683878d070e31ec0f78c65179916ce2d78acd03a607bc67045af83ae333c0c687ff1a0e16cc4db86310ab616bc67f8be1143a253449e921d105e33c436b892da9ba24b22d7c7af0c8616ba2d9cacd1a0e1e34a7d8bcd0f5e18dc51c8a3717c228744a4894d23ce2354417892529fa0ff43938387071e31ec60681f507da310467f856724ba033c49e8cf1219616cc0de94091e661f1c5f54c41993e4a5c2b58cf096f742ac0b486370c8e15ac62091390d1e132c311850f037a11445bd523d8e7e1cf40e590a12b3648f264fc7350a9e03943ac8521020a1c4c92a4795993e1e5466152978ac2234c45585e901064a5aa5ec4cf0e2152463cd8366a75f4ebc1585371a6e22f829d1d693242d4dc64a791a7242d4d1e007976a8fc71f8c3ac532388322b62947c73326e1487e4a4894d118a2354ab2520981b646828f6d5050ae146860628e22a31f187430f83bea1bb0634a5e50bda37e32f6a80883e932f265c9914c65830e4822609c1a517a7487c0844b718f5e5d845f04a198dba275a4cdcbd3127b15849af45b38e4e13242b290cb1b5206f407680eb019e4a3a2d5c9b70b560b3c49e85b29333178c86e9676927b2d641c98563127a2bcc609918e927b2d642b18a1902c224f43cf899913361084a1488f7120621d4454838b16120dac106821507ea2f9c1c083c7165e1ed498392eb0e7a1cac8d08b7094332d641c68a72927b2ddc3d78b5907f22f844a79161234e158c50c967716e216a449e42cf8b5626dc5298c65197a0b3a7e5ca23074532f67e58cbd031a0e4c85e87b525d61cac21087270c7a18ac48588f911fa210449285632c721d6c36e888d19e2568408e84dd03520f1c3ee50bda3da341a167c5ab0f2a0b3c1bc8cbc859f16ac3ca8c6514a626dc1bc8795217a05743da862b06fa30343c8890b11f221040c68407059e06a408e837318f6567ca9f931b99e2471e3b8891a859f178c393863d121623f449288fb11ce23e442088f710ea158c0c6862b078e0f443ee8c7b0ee207d43d3891b0dae33c4acf8095023a094c0d3820d017a0adcb2a825919fe039416750bd924e341a743c0c32bad32f661f807c98cb16ac7e58887179923fe47f8d06987706349d14c319f962b32610c7af21792dee85d893e943b0fd42078d068f2b3f2c65545ab94a616ac3ca4a198ac620a447b891f2d2e4d1c5b1862525511e565a685b316b2193c1c08b2f23de321c5bb45b3967e0de45ac45ab8b66287450c862b14a626dc2d58bc302ba333c2b1865511ee23e448188fd22c22104454892506f2327c3ca8ceb084249dc61d862b0caa0e04637888d11fa249431e87b50e4e0fb48ef838b0fba1cac60183390eb6568436e8cd88fcb10843cf83dd02ba072c49f861b011e04e499094868f2b100c399926f12be1f943ad87590f261e543d6869316f516ae0c385ab199d16ce52989b7183e16ca5fdc0cf2a1d16ce2d9864f2c062fec31e81610c56193c68985b5032e481406d88010ac65ddcbaf80bd238e0fac6104bfb8c7a0584315864f14722f340cb92050bc6036c32989030ac620ccbaf851f017a01f41f591c710012dae1f5950a8b6731945b596090f8218ac327863d06f22edc0cb841f0bc6242cbc088f711f6240c06d8563119e239c419838b2eee5d7c0838bfb186202f403c87271d0e5b542d98cbc96d73194315864f19562f342f1879116d6341c20f978106fa242c06d8563181a23ec481975f11ce20cc061810700fa01e4743c1f5083e065c3dd81672e321dc498d825298cb3194655837318f534561f594c898430e046104d1387022ea260fc1b123d516ae4858c1f11ed06d60c38d0708321ccca4888f72d5216b42d59271036933e62b1977499c30e1c63d4cb78e76152cb614aa983de0e04554437786ee2cfa643c7df10012dae2b1932c95af030c0d249b796d6338456b8d15136e344cb6d95d097ab030c1ed81aa96d733e45b58cb7190d2dae7438bd503de2daa65bc38119f12dae65b837919f12b5e4db8d1315ae338467c8fcb16d52b5eb3c8ad719f20de4b328cb6936f26dc56b9679871a33e24dbc9b719f152be399970c9d0f2daca578d131d0e345448596738f1a27664ec88f69d0f2daca578d131216240c4548e8715ae0de465b816117c60e04670915f190d59860c88bec9d0f52bc7438d12a95f59844dbc9b71a2a0de465b94af2ccb47bc1c08c869d0f05bc74349b7acca26dc5ea5665839a) (ReplayFast.packedGroup 6 0x5902a94c6492a51571632495c494fb0de453e52ffa2d212e26a7d09508a90cfe42c833f23591f0e3d092fe8eff065c31985eb0c8e15ec176816908365d446a787c30efd353eb0587a11a9d2e761bc838117395ad6693955aad530474a424f4da2d63d32b53cbeb2af94af60cb87c1240a4af4ad24a7d871a29f253dc38d070229ea437c86f10bd5a863dd857b0c8e1e141f491ff09f252823c3c7872b815a7e179927cad3b0fb4a7956939a4e1ba2b16c56b2c593b56319857b0c8e1134afd856b24924254b7648038cc2200c75e87d31da958b642c962d24915a0e09a9666acfb0474af9563f831a0fd4aeb548d8c921e84b1f45318af617bca43948d0f3e05843258bb708421b34afc967d0c765a0c9bc87450a6211f4857893f224604ec8d7568382c20d9ab3ec79f02c21084afc857b0bde521ca46813d030626e404a88810fc959e63c090c0accb0fb485091feac73126404d560ba1e60ef43475603874e4692af2c3ed2636528c0f39138abab5e7416744598276116272ac6392d2a1c7c72a55c7a2b243a2ac0c7352b8d55f6b7090aea43f0fd490f53798dee43a2956c0710a6237c28e9d0f32559442e07291d28a7f14fc8859378aacb21d416b550f8e6a339a885d10b0ca953f629a80e6a99310fca7e51bd87ce532439384c90ace46f44768da927e2432caac9754aa17058417683e729ae07d460c944128aa46548ac8089042609341b481fd0b9e53322c9c7bb0c6e0f9c323858329921c9c26485670b261e0c6d4811d11da033cb20959e83d307a414451bd87d25324393964d0f0623b268dc3fd1a3646f44af45ab8992359439385671b52171406780cd0b5614d22c9c6370992528c39385670ee2143c21f85928aab1554bcf55018e4e2f7aa7ec4bd0a1d457e8af8344a883098c130868f00561e84a204c818f063202a7dc0c31d554636202918ca43f0314aeb41ff827207fc1a14ce9a8961e4e1d483ab06cd1cde7e5836a88e70f9c90f42e98f5e0634321862f0af248345f18ce92f66575c3c9889f11421cdc39d80c5017e227442084732346222408f82e8a9db186c0e55483880610baa3fc2cb1f7151f627b80d4a36b3f2c1b4404b91b2012c01080d2a1471b3487b4bd397a630ea628d47d283e46d4217889f11424444448884121463144a3f51b5975646d46344ce9831a1ebc1fc8ce8a8ff31a4651818d248550362a7940ca8fb0f341eb8c72a81b147c39896c310514ede1e683d718e1428e5e290a319454d3e09c83ed03fe0d3298dc3ed28f94bceadc8bc4a5bf144c28a844f25c54a3eb9295e49f4719847d148ed8c6a23b2938ccc51d0e0ff292ac5670992505c10f847b0d9e4a2291ec747246303d4784521f83ea51fc8afd2310685449e2b392889f97175437e960a9d2b17148804d1da4361f8268dccc515ae0ff268cc8a907f610ba689d34f0ba9343e06292f3214d116e31e90ab08b6143a675d683237d33a67e5842e99c3039428f4cd98bb6575238fc7250e3d33161ec83fc995702f48894c938efa52b2648c0bd098531be2e08c1898833ab475b82c91d29306609c9768980718d45efc56724b92f760b4915e97b309045e1c79f0842520a5dbc79f08422e9a5c4cb8923652ea636193a910c92e9e3da87fc97330f9cba74b89883e174c9664adf883e065c1e24addab02210a46ecba711ba2e92561c4f70a0a188a52dc3cd07ae2e7a50fc1e7002a009c0f081430691286e12382dc90a719f442949b982ba192c4dc836a92d325a45f149bba24e50424dcc9b925d6355430c86fd17d126e6210815d0d9e508c10f81cb00ea186ca43499b81ca153c16b81070eb6083403c957c92a30394a0648538d061d122a2c7350a8916be2ab875a8b5703b401541b5897e150431887330c8606345f087af243d00160da85af0b56001442981cd06f22eda429c18706f24a1442989512e221ffc66240058b5e16ac0da8a1b0ffe287c0e681610be626ec4dc8bdf0f1a483c201926f13362f0c1c0838b12a215a423a8ba9171222a4a6b959f02720254968895f085e53043738b99078e001250fca1b0ffe1d1c94781cd17be03d45ec84031336153cbc780e5136e15ac7904a1b830e1ffcadc842d0716287c50d8c19250a1e349384a1b8c6e061cadc842d07b20ff41eb83c7143606c49428ad910a626dc4a894c90e4e159c2649711246649742878a5b1926033c35994d7000b07d454c86370e4e159c264925d0a1e033423192df29da5afc865870b232a00141584a1f830e18dc9428ad9109e214c4db866111aa20bc4928951193e5c4468d4a1b830e56e494283cd10a633ac4a897108b67061c1e683f72bad16ae0da85b3143616ac2ab890b11ee240c8b08833143e5c441bc8cc5018a429c9b980db156e2eda50fc3790f29286e2d981b506f2330a2d9c1b50b5e2b0c2d985ab1216031447b8e2322c2036c50d920515b9286e48583810c56031447c8841143a388c06d88fd124a23dc8b08557178631bcb888ceb1aaa286c39595eb1805286e50f8a1b1aaa1f9439585f52ace33622d9c1b5158616bc5ee880115be16cc6744adfa41e347421087b525d61cac0c683cd17c6228442091bf136e483c68e879f114a249444f889110ea0fd40b0836b111a083417082d70746036c07285f91a32575c86580fd23ea343a56ecd1323de5c445ef4ac3836a)))) (q (q (ReplayFast.packedGroup 6 0x10fcaca42e9a9862e7c52d82e892c31e349068b7e916726f43c688b312c626f43ef895d0be60e2c1bc89a50fc600142ee97b9134e1eec1f4878d0c5e29e44b0809503ea100cb4d8949129a4384417887b124a11cc1768bb31336429c5da80db21a125864de895d0fc62e14201855b2f1e48744b08b86934f1eec4da89b31762269c5c14a798f7617cc3ef8d150e4e1e0c3be923314f229f453d877108e6162c17696e5087e2ab253ecd150f061f7c16e91bd0e66512491e4a7993662ec4a858b82934f0bb454c8c812a1526961c589630be61f8c002862f0bba26f44ae878d0c6e0e044d389a5173a2df4201969b2f722e2c4a48ba307d6438404a95a1023a163c2c68771087e430452c895e92c726f44ae8963071a483c53f4963937a1e3445989630fc6001431785dd137a25743c6838b071a29f453c82ed08e629ee8c3969a92bf1c748508c452dcd22ce1fe84032d3622cc4af4963937a257453d49618dae4afa4aec1cd071a25743f180050c5e17743c687df0702191c2018a93241e17c44b18aa112c22e2cb4d83ed07162a144a4894d151a05a4870882f10f624940fa915f13360bbc56084750ad22e3455a8ba5157d2ad62d581bd220125760cb87bb0fc60014317878d12ba106c90280db08062a2c5b58b8a92bb0de41c581970c6e16d43dd97b90fc6001431785dd0f1a2ac42018de7153e2574b4d8b8b03ea0fa44a4894d21c220bc43d892508e6266c1798ab50b562acc5d2d2bf0ab64c4a4f7c5470dba27ba5c5c3fd24e2257c301952d113d26f63ff89bc95b75a749384a8586f2597a4decb8b150a1f8c002862f137a2b6c0c683f524e12e2e54289bd17160f3456d48cd919a33725c5ca850fc6001431789bd15b606345c5921f17ad2e2e4de8a8515b61c9c542818d0fc60014317863707ea2f8caeb889f114a02f4467882f124a2f7c0e68661193e2f6a56dc1cd17892a164de8a85198a0ff43f1800501862e2a542c9bd0fc600145428bd7018a2b6c5c54b8d8c3218743dc925f0e864ce25c5c62f071a58fc5624a85937a1c9c5428adb879a0e345624a85871a1f8c002862f0c6e2b141fa818d17c6575c44f88a5017a233c417892517be2b6c3308c9e937f156c3308ebc937b1eec31b83810c8e2e343ff8a85039a2eac1f482ed137a0ff466280c305b636c47559723262a4f441a149bd95320bb43ff81cd137a26fc2f987bb1902542c1c58b8a950b2e343ff8aab03de0e345424b8d8ffe2e341bc81cd17712e361bc838d0ffe2ae256ad69b1166520a556c5f3012a15ac99084b293371cd44cd4a198a9e28624eecc450ad6311c5c848dd9932286464e47e393ba1e34bdf89dd070223743f1922f241e07345cf49dd93ba061cadf838111ba1f8c91787ff18e527b62f581610af6523489887bb0c66191c22c856717d6132485591590a1e1454b3694791a2a4f0a46ec9ed0f1a5efc46e4aa58cc241d24edc5eb087248cc3e792d691bb0e044f687e313b65a0c552922f155a2e942ad8ad507162df404a873308062374abf921c95ab1f8c9178aa50702276cb4189ed155a2e942ad97b117452ab691789a7134a1eec76a97b9174527be398875b123e233c8b08b8c93db1f8c3ff922f13ba061c55689ed152e322a4f6c7e3245e276c3ff8aad13de27b44ee81872d06058489887bb0bd618cc2bd8ed5190a158456a8c8f291a159c26490ab1956145256ac7e3245e2ab44ed87ff13de1eecb4189ed1daa32149b7923b13b92ab61eb95b913bb1ffc55287e3245e0e045d549db955a2b541c087e3245e5e941bc8c6313b64c8c63049dba45e27744ed87bb0c6615ec5f581991daa5ee462f4ad586f21f8c9178ad517cb1ffc6344ad5ac962ab63f1922f154a2e72553d7490c3e51ca552c1cd0fc52a2eb4d873317c925a689c96648fc70e343f148cd8dba15844eb8ce68fc7073c55387e312d218cc2f588cd0f0a46a421f95f3023a2a2c1fe8cc51976483c0d28abf108a1c5c2ad88c909d92a2e3f189690c6617ac4668785235257cc765857b0c8e0fb455285a1151647fc38e8379155a05a454c925f2a9e1a3a556d20f15592a2e2d083ed0f0a15ec3db8a8b02d2497caa79138954f23343c291ad154b1f8c4b48a938806483c49e8abc95173a9498d8a8a8fc7073c46687850c66490438989690f1a07bc552840306f22acc062855b0e661f8a4b4c1cf119a1ffcaf9811d154e2b145498bd70c6225a2549c8cd0ffe2a9c56283cd2be604743c28ecb0bd615ec3c391ad15aa1b742b0838b06f22a4c55c816921920fd468d50c98c8e0fb4af2935721392a9e46687ff03de0de455c4aa5832e5a82466c1cf071a23324acd349078123361c088cd1542483c3ff8aaa919b5b441c08aa70c6218cc55289590b423b2c2f5857b0c8e065c3dd8623097a2a7c0b4841b240a44c492f80db0d1e233438790c907f95b4e46a9108ada33b2c2f586330af6191c552856b0b4221648d6844d039e49246ac95d30ef61f3c287938b09964a54347847726ae12c2b5ec4c9291a49d2552c7ff15565ee455256b78bd618cc9c580d31ab241e28bec22722f94e469b4939099030fb464055f787d257dab01c3312c052b7e3e08ade8cdb0a6c3364235806608d27abc4e51ead5206317948088b317bc22c41718bca05c2b20d5e92e3947162a791c4a5671584959560b8b9a) (q (ReplayFast.packedGroup 6 0x1ed43ca838b17ea07d48af83e707e20f5c08e96e52946326c8d092e926890f9e2f1862b121623e487083ed03d20de4917879503ea457c47e8925120620cc47b8875133632741f3856306f227d44f8890b11fa249447c90e10c56178c08e8ea52dca30dc2c6875f29461dd43d28c9b0eba1d6c8d08715268a111439780dd01be062440843e783ea0fb40ae959f2a7e26ac64c87710fa216040c98a3517d6326a1ebc56313e627dcacf953f193223743b887830efa246c4e6878b174d0f36485890311522f8c3da83cd25d61cac3cf8421121623f4492815d0702158c1c5875b17de1b74636888d0bea56844bf953d24b252c21e6c3790702316a0b3c2f902ce164cad2872b240a036c1c98bc3041a242c47e8925120620cc47b88750c56178c2b190a705a64f5c3ac875b014a5bfc37d86932259059e17c87e30b2607a455b83cd07d25d3c059922f000a30a406d81970f82107cb9e8167121623f44928903106618ac2f183e706f2158c853838b020e4f5c03c80bd034215b4497929d0ee210fc1eb90c5104630b431e851687af48bc1f494d71a2a0f5c0fa934f04a600ac36b80ed0eb61cd465a43e7879a0fa4ba781e9156e036c48588fd124a240c419862b0bc60de44ad8563214e0e2c08393d700f202f42b683e705b630b48628db1294d0f9e1f4974f185248bc64981970f82107cb9e816704c60f5c0fa82530dae31143ad872b059246cc7e2879d0aea566c68a43d785ba2fe43938d15221a0ae21e6c37903d22adc06d841f032e242c48188330c56178c2b190a707024f5c6308c1b017a18f43938d1507d65b541f38c2885f30f5c17c85930f6a10843f1815d0f3e57e497581e9114a2a645e186cf11460f1c1e690a9144242844da83dd03ea274487d9421056e28649c48cdb0bea1f92451c7e3114a2f0c1068421111a07a429880050c5e17743da92eb0e5626f40c689eb140a0b6c5f183f5113e2284451900f2bae21d442088ab0fa60cc416b91a3204a568407d80fd0f4a16242498c4e940b10844f587b525d62f0c39583ed031a08345f183f5113e403caeb8875047e0b5c07d8e5a93d70b742d283ed232d26f63da92eb114a2f0c3678a9903d214c4002862f0e5610840ae879f2bf230f451083ed214226d40fa83dd13a243ec67289bd056e03942a78829105602f44678841270e06aa4e8c3ed0f6a4bac5e186cf08422234177815d0f3e57e4554873d01d6566c9a7802a937b43ec67282b701ca27424dac38b180922960f48531000a18bc3da92eb0e564edc5e1820d070231c45f1818d07ea227c45295d710ea20bc49280c505ae322407280fd0c7a32349548c830eb526ce217838b07ea301217cc41b032e48940f4859305f20e0461142f9ab4a1cac3cf819708361eecb9e9225240a036c1f58c292e9e0be417b825904c2098c4d28bc307ba083410a92650a5614bc1c081e913d60b4c015868f10fa116c41890a719112696a118bc287af0f5c2c987e302ba07a41bc8ca118660f340c68be31142210487091bf0f6a32e41d2922f07da330ca5185dd0c5e1dc450e91a30716162c05e811d17fa10fcacf9498874b07a44d2425d8f6609741d249a7817a1b5ca2d959c934b0e041bc8c6687cf55f4a0543d78fc605740f483e7078e0f5c1bc842d2b56331c6198a07140a319c20f8ab718525d3c1318c930166269ca6b8a05140e34549a78cb901a600ac2ad80c51d8603b42b843e78fc605740f4838106f256ac6338cc71866281c5028b9907ce2adc1318c2901b60bd44d289a78f060ce48f2959f236632cc4e68a19197d26960f48d152a7e32e408e8d0e92c703244b0c717051525763ef8592926f126c37448cd8f9e0ada459c05d0ff1202e9328bc28fc707a40eb459383d22002174cab108822aca0f4c2e92f8207a22c7c09521a10fde3178631136d07a63ff82e903d234ec5eb41e983d20fdc2b3856b0b1e0f3446643f78b261f8c00285dd03d20ba40c381b10c6e202c26483f7079a33143938bdf0a1e02f4066843f126e04740918ac50be6568caa996bf219638dc47645b38d5223b21fbc80b0fc6001431781e905d2061c0d885b307ee49c22d9c62f05d206c431b872717be02f42d992f2901707a417481b10b1e0f3467380e30a9e03d43a3950f1e410fde1fb92f28b270ba41bc87e3000a18bc0f48187036251142138c5119460f342d994ab01fa2b6a2c7d5b905d107a63f180050c5e177417481870b26163c1fe8cc524e2030c52f83f11086211446f887310160fa4176919522be09640f4480b85d2164c2c787ff198a06c41c0880a8b1f1ffc174818712ba163c176838b0ffe34543b88c810fc6001431785dd05d2061c0d892851166212c2a790e108e646f460b458f8ffe0ba40c3858f12bb2a5c5eb458f8ffe0e041c58bf3155634543b887e3000a18bc2ee82e9030e0e0494288b3109615848708c852d0e163a2c9c7ff0b2522ce31785dd030e4a14adc91131096068497c4593871a0e2c1748379030e2ffc55c8593198a2fb22c9c8b303ea0ba41bc8a0914161f8c002862f030e10049428ad91096213c5eb90e1105e21ec492859313363302459c37907022f92174c381137a25743f1800511660de4174838b12c2258c31785dd0f1a483c5d684032d365ee45c58949129a2ef40fa90e1105e21ec49280952b42266c08e8bc10b1a) (ReplayFast.packedGroup 6 0x66cba19553056a0adc50d9132937f059c9918cec9177059c9918cf690d3153c33088688f2b0fac3938d150cc21e52434c3eb0362146c0718f108f2b26fc91981610be618dc0b387e5144e16c467794ef13da42b416e95b3202916c60d8851b01c6153c788452f80fe18dc0c381670a5e317420b886923c642d463b883f0bf21c9c0d589ff017a2f7c63c452f8a5e01fc2d88693a7b200122d8c18702ce1a4c6c889ff117616c43ca8ca7192e272eab791be8f2b061c0b387948b63059c39385b1194a32a42b589a48b63059c2d891e3199220fcb1648bb8bca1b74ac888b986e6325a3cac5b110d2332a349c57b0be618dc32381670f760fac45c88bb263a329c6528693018a156c2b487949177158424185f30c6e059c3f2817706e651ec83c8ca72282031440148b987d61eec31b87270cc226fc45d818702ce22e24dfd2330f762a9c4de48bb82ce4c7465248b988b248cc2f9837313f61f940a6960b238a2f7c654452f82ce5a1203fc16715a2059c63f89bf1396334c0c3807f19d642c203fc167030e31fc9e08d070af626fc0b085f3148228fc323807f19ea168429789bc80ff059c3938c7f137e272c0c393c11a0e05842f986370fca17942b086dd0fa6059c669857b02c217cc5208a3f0c6e191c0d891e12cd2570408e843f00fe340cb5e8bdf01565b7a03fc18708d2123c45c88bb00fe21042fb94849397059c0c393c11a0e44c41f587bb0af605842f98a41147e18dc32387e5070a33d460889bd012a497cad090b1214205643ee8d0321da56524dfc1672b6e31fa4deced5026a21624dcd5a9107d256626689590f8600aa349c167194e0564654452fa4be44e21dfc69302ce01f44de8c7d1742059c63f83bf18f6048c317816f028a1e3422b852f18d6063465e81a88a5f18dc3238c7f0f76065c1f592051ad6188c3998f550a5e1d1a22bc1672b190efe0b3878d077e31ac0c6837f18ba115c85e8c7688af05a42f5857b0c8e059c4f089e502de115c63c929718ea497c4dc43bf82de059c1f583bf2b1926f61c386929373168476586370e4e21648d689b92ba647e24dcc44d0ad64b724dac0c5137d115e2f5857b02d218dc32387270ace13246d3850f2716115cb5e81bd037e4e4a4d9c0830102301a4d6c1bd218526962649748877f3b2c2f581690c6e191c3dd81972262106c9029473077d25762ad880292b3570497148dd82de073a2f3d0f312b1124624885e6914b103c49e48a3821e4e72408c7471ebd1a4e34988008e2b1cec2a180e529691a4e1fe87150d251f962bd86470906158436e96b521391e566a78ebc8e2b0ff40b381cd17422f443c68715177606343d7840f240625244a5884123ce438447383a324322f343af8bc702ce46fcb168bc88e2b059c5e8878d0e661c545e681292432236c4719161108e347238ac3eb02ce2f4439987bb135e26c431b86470e2a2f2c3ca8bc70b4215a4afd87e302c25a0c89894ef1daa1a3c5e484cf0ab6031434597431d791f8e1b98bae8f2b17cc24185610dba4d7c84e84151a4e2ebc374816129dd1c5628d80e501ea1d1c78a469382ce2a040b38aa315a21e343498abb031a103c90189491082438490c871515991d7e2f286dd061e1e9a38ac167237e2b24b16893d158d1a4e0b38ad10f1a2a8c31b86470f76065c1f587330d262b340a28d430c5e1ddc6b584851eaa188c36b86dd0e8e2b1c26492be8d270fac0cb87bb02ce25944b386370c8e17acb42920502d2106c89883bf8a5a0f041df910304c64e7c3d092388b4b156c5644593818a3022298c7a11af111ce32692c887b30bb423943d7890615d20f4d5c70e89059e0b381e903a9059e4ae8166879b04cc177927c874b392407d8efe865f508c048893e82cf1f8c0b3832f02ba242c48188a911f221042b19276865f164c0b382730fc60e941eb83cd0b4a10844468bc30a622edc10a80050e564f2c3da82730c5e0bc4ba882db01860f64139864d03d20cbc6d88eab201e5c8c06a83f5262a28848558f6c865f030c1ec815d03d21f5c3e98331065e5354acf956b0f4a0fd466d85610eb624844948841106206ac97481048b4b48bc002862f03d20f641bc8ca107ea0634743456d8f4a40521e6c1e907b21f8c0ae83cd08421e7c5e189b90bde2edc00294230c5e072c0c289b31142210452f43d7874a059c2c983d904e6030c1f482db2e9e36c475590c5294e03521d2c59302ce1f8c1eb856d114a0e922b6c27305b61ed40f483d90c9a065c20f8ab72e7a15b41d295a50fb21f5c3e992c5178616d42968a59042a030c2d280d51b324484a4491cb0992116a2d2c2730c9a512c6a2916b257a181cb37456d84e630a4a3a94432b0a53ea1f3c0d50c724f0a1ebc5930fc607a41eb88a52b550f5e0f48ab7079a2694ad243cd83d256aa17cc9cb0571059e17c81670b261f8c485890311522f8c1e683d708422234178815d0f3e0dacafc890b11fa249431587b5176e1cac1f3856d05b6158c3ad86d70dba30e4ad080952d1115b6395856d0f3e10841ee815d06d61b3c44682f12bf2178c0fa83ed13a2428487d82b7017a4e243f285f52bbe4f5c07291f519ad15b621d857d0c0e158c4d6875a87cf1b3c16e85a52846087c1f681cb0032007c307874921421f7419b82b087af0f3448588f921c218ac2f1815d03d20de4613922f07da))) (q (ReplayFast.packedGroup 6 0xe961d28eaa950b03fc77f4181830205ec2ea4a7f8d861be253ed0431f360c547a84a7b8d56219253cc64d2441297e94a81ca94b72b441bf8cae8ddb1b0c3764a21808e51b250ec94706d1282e2728ac89413013402a8516940f03c488d806d01e128166f48ddf0b1235aa4ffcdfd232257240cb914c93ef120c23049f5814a09fc06549f38e1627b24f8c9f126da50524f8c03922cd27b6148928693d7128c8a049e580de37c24edc6b1054638624e8c28d2589272e3579300937f0d5c93549b58a5643ea4cbccfb1a0a1104679486990d22d124aed63316b9238e0728b56919323245a28407166d16c62d888cd87ea100c5a848c987ea0fec59a48038e66200a386c70d2d9122ee07080e5179521a612d807c90071cd45ba47e58dee188a3cac0c716dd1816b0085b1968a103c5ae45a581c62d5a208d0b108222efc1fc8bc8882310142088cca8adf54cc8a644918f5e224c9098ca888af3ca4aa18f3687ef332404185610dba12420d6d2690a26143c30b93d082a715e4a4094c90c09008e0d683bf02a6008c0b38c7d02de09cc0b38c7f0ade05141fb84568adf059c06186370c8e09cc2b787c90f9e04bc63d81231ad63a0c330914b212a3d4406885610a9e010c63a959518f115be0b380c30c6e05bc22b8c7b024606947a9883f108619848b088df1ea2503c3a787712cb24b3a22bc167018609cc2d88ebf10061c5c63b441784e643043ee90491ed90fde2f5857b0c6e191c3e487cf2bc652846ce811109f216921dfc1530046059c0d68c7f18fa09cc1f787bb0c6e05bc0b387d30f1a115c1df8005028a048c1fb816704e648140cb80db0186503463c82db1d02359c5f580d4877f09cc1f787bb0c6e191c0b3816f025e3674088868b077e0fde6328ba0877f17ac0cb841b273e43141e241ad870e054a0accd2b1f95054e40083bf004615bc0a9841707ee00140c38167018606b463b871702b246fc2ad8c79108a20bc464892527aa579c91480792afe31d20d6c0c3030e04a40d64417882e030c13980d50f29105e06187d3025e04744dc81a482a7054c0c380050c5e030c4dc81aa82a709cc0d881cf02a6030c20b81670bd618dc323880307ce1eec63595752926053441f87e52c5a31d2401c66124923af43afc56118e9105e0b389e113b617ac32383ef0f760f9c4de87e918ea27bc63c41538362073c20b80c302a609cc7a685eb0c8e200c3af89db0bd63a3433088690f9e0c8c760486988b209cc4f493f51b524ae40f282df099a447cb3396709007059c401866124923af42b08ca4900717ac323875e82a709cc7a683ef018617ac32382730f760f9c3f489db02ce21a40d2883f2222233c0a98a33137a33bc2b0880290d304743e9812e8fd318dc3eb8bde882f061c8f18417107e17e45ea47299f3a0c2c82245ad82264ac22b7c3bf004615bc2d687288f2b0b6c755472982ce07345d09539179916b613980c30be6576c0e681671742191c33085ad0ebe3af4394855b17911d7eaed958507ce1edc3dd87c706062752394cebd249215845e345ad82ce07344d789b10be6191c3e583e7100615842ad8bc7137a2f222b7c16715022a8c2b78acd1a864864471884715ad169638087288adf059c06182730cc215bc2d88ebd0b5a16922d8c5eb0c6e191cac283e70f8e36722d6cebd24921584563456f82ce030c2bd86370c8e09cc1f787cb0fa6065c311812f097a04740d28845119215bc564863109dd15be2bd84d71aca4ffc4f78aca877f008c1df856f02ce2b442f9816718fe061c13980c32782341caed85ad07de0dcc657816102ce17cc0c393c11a0e18cc2bd8a41147e191c3f28cf50b42497c89c83e7137a257467e45ad82ce061c9e08d070c8e17cc13987bb07ce18cc061816703620b6c0708eab1cf219843eb80f5271e2f7c67e43bf877e15be0b38d08877f059c5688167039a2f42011c3bf00464aac0118167070e31fa297d5512f36087a011c80100460efa20bc417216901fe667899719fd008e1fe852f00fe0d940118637030e059c2b7869318d631ec3c694930c5e4c0c41f81ab18f246fc05e950118ed15be0b085f30c6e061c0d881670ade31ac3c69493260620fc63c91bf18ee1c9cb168bdf18ea1f9406687e88adf16b43c6856f0ebe21a22b7c1610b621e54a7781670b4215a4a88856f0f364c8c5178ccb0d1e243c267957690d3061c0b38ced139633223afc1670bca1b74ac89323199516b639381610be618dc0d881670b5a1d7c2b384c917be5d2405e80cd0fd21f94664841129262a5441f830d03491fa62bd87cb0fa62facb6f91e08ebf1e340b38ccd2d46524c54a8931107e1d7cb168cee8b5b1e340c381670fd21cc49818b1502a65c6c2d688d5126220fc4a6962d2426332490d86dd064a1e9a3cac18702ce33344e58cf68b63059c0ac93031995008e1fe816700461e5463d932318ee1774317816707d618dc0c387271a2a19843b885b118f213245ef850f017a10fc56e81aa8f2b0ff40b389e113ca0fac3dd81610be618dc32387e518ea26f463b84551369008e0c38023251e0012011c02307f911562bd8d4e80470fac0b085f30c6e1f943ca83eb02c217cc31b81b110d222eca7789bf2bf615a4a88856f13a2079c01181e103ca115446689d493a315a42d0913107d61eec323868f2a76098c267868b2186) (q (ReplayFast.packedGroup 6 0x3b3404a844116a50d260e68b4516ba1ebc3c68aeb2a1a18140c8894923ce0e8c170866102fa232c48783490b4a49fc85f414d8ffe042c1e387d707d20fb40e6814c9373030c5e9414da45e0014317807d029a0354330896b19962f245ff8cfc829b48bc002862f00fa01e40a68cd317a2030c61d8845105e040c08480db01c615846818cf50992430a0a6c07d01862dc45dd818713720532576c16714b70de459f4a59abc2325a517cb5512d601f2465caeb11962cda4c8ca2f02ce2642520cbcd02ce2bca50fc16715d125665e3816715d9210e85b857b013a026498580672d6920462f2920087ef0e1c63b41ad8ab61584676415398ee0dc4653414d835a06aa085c84702a605341fb8a6b070e2c9c423815302162d543eb83ed00fa03545fa410b8216054c423814d07ee29ac1c383ed164d042e31a8153108e05341fb8a6b130e262c3238387071e0dfc5938b01166e05a43e987d70f961ffc1f48a9916ba210c5a985f1067e15ac6118c2712b2042c0b98810821715ac2f881690216153c5ab84c9218649642d881c51a6125662b585f10c6a191c2e385cf0f422dec25992df037e4612408c56b0be205a440884c9218649642d882db038a36d2408cb5712ba153c408484397ca4a5c61043f7836223ba085c12d02160d220a9c64f078e305c1f487ff029a211c3e987d70f961f64330865f07da0f1c0e6807d02a6164454c80c30c8e2f9424895f3278604744b581a5108622ac41e88df16e2332c19f83f691bf2fe48584491871e05a403e80c30c8e001450f8123034a210c42288ab107a237c492940f29021e9421f922912b22dc45098c01199612441fb49598c8e290460890b119ea1246289850f184602bc26589dc835b06943178bfc82a70fb403e80c30c8e0f1c52d8153000a57cc9e1811d034a20fc8b081ad06fe325c248896b0fd2329a0d6cabb11262aba0a9c64300fa030c31781ad06fe048c64b81a5031a1ebc0a980d512d6329a2c8cad116e22aea0d6cc1b157505364238647029a30f44c5898715d62c9c3e987d70f961f643ff8b5d070e0dcc5358b370be60584ad18661188e0fac52c807d035a4f0cb41813b12d62d544ac8514835b01f408e8b2716b24f142ee87771ade25ac5aa925d035a2d5c4ae843f0a9e4c5c46d8590988f4cf45a24c3d829a193c1e38c178ffe0efa602cc7707ff0dcc653414d91ba211c1ff8a6b0be6211c1ff8aeb130e191c3e587d90ffe0fa41f68b5d168a01f43c6950d0cc24844487894d029a036c2d28925030604e409993910e56491c5aa91010fd217149e8407f80fe341a1ffc1cf0cbe198442383c7180a1ffc1f483ed245e2f445dd807d000a190c3d7818d018615e431781ab107e458444e8af9259e3e8425e83f107fe1cac5e595a302c214cc2e78330980b073c32d865f0cc20fa40c388470c8e0f1c61e8c17192e1f5c1f6922f2b4601f400285dd180a03544b58cca982f061c4238647078e1f5c3ff83ed245e01f400280c30c5e17740d58c17107e3014a4980d512d633f261ec187108e0f1c61e87ff07da48bc669807d000a478c061862f23ed30f6423931f109621041f6922f00fa00143178c3a9873061c5dd4c338ce64e32616c733272d10261ff8409195d0ffe6c883fe984f453c0d64c238b02561492f92de9843159c5ab4c1b955e38b461d4c178306568c0a694e3242232bc8ce8c3a980b18bc08e81ad035210fc42188df0b192ffeab78c3a97fb59f400243ff87fe2eba5fcc33f19e92c8e0b38b2297eb19844b54bef82ce5842198c33106cd2fb61e3948297cb158404192ae908f211c450c1cd11412f8e0b388cc91431ffc0b383c717ca0fa44508af707f22ba2450c3e902ce1ffc30283ed07fa0f1c5f185ff82ce4634b86842f0e561cc444f88a116964584a7488c715f2036c2fc85ff2cc613bc5a44be582ce2f945f687ff02ce2fbc1c08b3297e7153c9414bef87d60ff41e38381080a059cbd2970d085e2cb4395889f11424584a7488c715f2036c2fc85ff2cc613bc5954be58ffe059c1e38be517db0e045724be582ce52bc5f1d66116a12f6e2a796dc92d7156c38b896a908f211c1f487ff078e0e340b38a7714d20fe61fc8c20908f0e340b3838114c9054e421884711be054a5eac1011cf123d647a8de6978b00145ac4bc1858a0b2c7194bbf858a3dca5decbbd1cfe04047904bbd81fe03ec7694bb5976a3a8407f8e76976b03ec0808ef695432a845da42c18dfe0b025d8c1370a1126765d8899c9773045c17e4bb5a0ca397c245905e976744e43b790a09763059c51d4bad887610f4a7e4ba58e0a2e9410d4bab80324cfa5d2c7bb04d52e8e7248eab0202404a113c2271f752e7e11e8e9e950b2a147244b9d8a02418a5c6c00f28bd09b6139826c9717174cb2940f7889a03da5c3c0ad052e4c52542ca8520252e160338e449707011ca8a4b7f84e603425bec60f2f5d089e1138f7a96df24343c2924e96d718348a14b158c1a4bc256ecd4315452b6e307932895af05740e54ac58ae6544c2ba4ac18086541a55fc7070e852ae636187470e8638dc38492bb18a52ad67e28feb057e41a2556ca792255206e2b0881a95573dc417f4aa98992505a553c06f27112a865509061091a3972550c4870912398254bca951f160c347964a9586160c847a34a938b825d62113c2271c91) (ReplayFast.packedGroup 6 0x47fa466c0d523290d2e06a834a868f03541a3434d81aa0d321a2c0d506890d0e06a834287df03541f748a78a16272a44fc0d51fb1224606a9080911f0354a7f48738cf63952438c1e52881116e338845a8a93059c2a4486981aa48b2422c0d5260d210e06a9454907f03548af47c5808a527a1dec7c50779207e06a881e8d1309fc525453f81a253ca296c97f26f113b6314853e87f315844eb42fb8d120bea1f6c5cb0a590fa66d6924e877f139448c433182ce5762145c0c509d90a2606787e881ab0344198828907da2c7c1458b6d01aa0b6c3eb953685170344198828916b60fb458f863d285e0fa45a783c707ea096c1fc8b790f6a0b6c52a828b16821084b308af485170a24068833106f22d6a144c167066203441f48cd107da01f41e3828919f6096c421428987da059c03e833101a223bc9178d050c5e0fa46688c3b108a21cc4178289078e18f40b3807d0186096c1458713067e34042a78ce0867f13242b290cb15364972144c33102ce0344477833f245e3414317816f07d233441f6807d078e0c1c67983bf19f6030cb578c3b137220fc4229111105e21cc28f8cf3010a01f466882db04b6039484b828b051234045e7961f10b6223c1c8840715b90efe06490dd0e2e0efa421d0dd12c621cc422433f81a20cc41f4816719a20fb403e8b711a110cc619f922f10d2059c1f483c710862d342f18627213248ac47e83f1124a0e2c1bc8aff166a058443887b50f3e477c198872b2b3e470c5a3487187d221a41e383ed10e1210e466833f245e21a41e3842f10d2059c1f6889f114e22448d39099163a178c4218652919b0fd443444098bea1022449c8fd06df24948e1433f87da21a40b383e9078e178c44988cd12c20fd419f922b0c520dba4b0c5e302ce2f9c44f88a71122469c32988432d2e2c5a449c8cd17ce288c44948cd82ce0e3453448938bc6059c5f388a7234e42643298843163921c60b388cd085e227c44885e326b648ac590884316a121a64b588ef245e2d6431385d907d22d142b1865111ee4444434909715d521a64b588ef112648bc5ac86270bb2158c32888f910e223dc43a83ed00fa0fa41e382db10d228f44648a5d16ae2b745aa80c712c12b763da864d0c7a29540df81c517d65c3cae24a5d81ca577252acdb52a963f6a51ec96b11de1ed40ae922f16b2189c2ec85630ca223f4492842117864bac3cf872b0662470c3028b52912725ac5ae83e9168a0fb4449807c8b23061c2c8496b92d628be06881d4942b03440e9496b91de48bc1f4896b199e17640ae862b07da01f41e380c30ac6522c32893d7030a180430188f711f2240c06d91611082231c41981cb034a13bc08483f1023a332c03c863d15f2334c3da80e5199a5c2c5f5496b831a23bc917862b07da01f41e395d5213223e44208c3a92bb0344400490f8e562eda477c0d103ad23864cf81671479237e65681671681232e57b816717a122860b38b5091270f1c44948958c1e47ea449c78d081e50c42fd8c24908f1ccc96748438bf617e452a483d9e8240a42c4903c90771764a23481983ce079456f8a0e8fd3079497b893e8c5b152c39a8ed08c0b1e7c0ae864b0bea5684a4e8fcb043e186436792ea8bff0df4604459181864cba0b8c5610106239c455883d02e24aca248c67126cd10463bb8b588813058409c809103050f9e470860118550efe97295e68747160c0b3812315b90dbe1c68a6e869305f4b84433b8106564a16fc191168905d6a0f840882a34bb4963406b80d644020a6ccfd1126329a081d4cb286e2872068c8470206053453580d105bd042e2d892c081a3040c3ec87cb0fae1f4c0a6810b0c8e0fb406885eb25ae57cc1f3833b02a20cfc2528a2e82a30b6c42140d182061ffc5ae83e9168a1ebc1f6807d0f1a1f643eb814d02162d640a880d116aa035451780c70e2e18b42b4883b16ad0346081810b0fb21ffc1f483ed16ba2d143d7878d0f961f5c2b580d112ba2d5c3f0894d11aa20bc4928c9e82a32d6403e8bab16a6488c4f78b5717be2d5495a80c70e2e523a081c64f078e305c0a895f3023a191c1f685eb0f960f9c03e83e90ffe1f5c330810b00f20f1c061896b182606942b0854f108a237c417810316e2036c6658cc9219633320a8c34907d20fb400281511532048c03e87ff0fb21f5c3e9836f029a042c03c83c70186304c29e85610cbe12420a8c12300fa1f643e587d7021601e41e380c3182605d42a7855b02a232a40688ca686df05340e74349829a1ffc1f483ed0b2201f20bac5df024605d40d242e18dba2d4a16fc387164d0536450814c81a3159c068414d829a042c32783c70fa61f5c3ff83bf05be2d5417083eb00fa035406387172a6e3b74a2787a51dad0b865aa855b0ffe2d745938b450cc205f44778895025e0b845ac877714290b7e3ff814d078e193c1df8b5d0fb21f2c3eb810b00f20b7c1f5866111de03442d28b5717b6153cac542df91de1ffc6238b5c829b05341f483ed07fa07343ff87d702ce0f1c16f80d50cc225ac5eb8aef082217fa16fc7ff0fb21f2c3eb810b078e198406882df02ce2bdc574836f15e1034686b864709921fa42878a5d01a202ac74a918485bf059c30285ff16a2539c5ba414d82160f1c0a687d30fae1f643ff83e907da48bc03e8b5906922d5406a80c70e2e28bca9a881905be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23dc47c916110820fe4ad0811d290a4d1463b84eb235a31fc26e92f487f306341fc843707a2059cbce8385181110de1fc862b0bc6059c529814b000a158c32888fd124a23ec473811f031a2fc463b86df2bd64d14395811d176e56d48f043f98c56178c0b38a53017e052c00285630ca223f449288f9108217d4326815d0af6497c08f8859089a46b408e8465219a52145f88c790e6a57aa0a5c0bf023e178c0c68a530c56059c2c18c3f1216158c403807d11ee23e447e8841124a0fe439595eb17e2568408e9345034e052c61b929d18ee02f41e3945287f345841c98bb7173505360b3921917e231e436f862c817f047c2f1818d0c56059c2b1865111f221041fc8437017e00140a6811d0c7630fc9a29485035201f46028c5d175a0f1c39387910f6a471c3ee414d94a602fc00283f9086e1b7431585e30ac6194447d88ab11ce05740a640bf87f210dc36e862b0bc6059c2b1865111f622ac47c90e1118e210408f818d2432278c4ef80c1017e3014062846b0bb502fe1fc84370c56047c0b385e30ac6194447c90e1243231743c8891b0eea1dc461f807d0b0620ec3da89df13c615e436e88fd124a21040c684d729460f1c05f81aa886f059c08f8c7506e632921fcc62b0bc6059c2b1865111f622ac47388f921c2210408f8a5302ba0fe490c8005086e1b74b54814d8c76053221bca530c56178c0b385630ca223e4870811f07f2486400285ef07a2240c4198841031a5e74a428ced023a46c489795a30ef601e45138a2b128a1aec67a8cef139a2eda1fcc39318ea23f449288f722c213ac0938c7e829b17bc0c193350691049eb038bb6823f294c09385f5090603542f1818d07260574315864f02ce48bc00283f9023a04e408f80951216052c49788f711f223f41e996350ee2458442090e1124a07d498d8b7b034e163405e843f0986158c23693110dae053452a965b09821e6492c934519ee1d743ad872d077d053698881f501aa2a644af82cf17b2200208fca5307f204749178005024e120c06a85e3031a059c61f890b0ac64d144978935253a01f447e8771017a10fc49284c318121b7c0a640dda68a047c06e43f987f2294c0ae81272b3e48bc00285f502ce439403c890b11f2240c8708833187e01f421b86d70dbe2fdc4938c110ab21ed42b180d529461dc4b2e843f219a1aec605443782ce294c0ae81272b3e0fe448588fb11ce30fc03e88fd124a240c41988f921c2439403c922f000a120c06a96090f6a10dc3b894a30c7e15662ac8c088c7f242c481883302ce0df42ac8ca6886f158c2f1965d0f4e1e445fb95eb086e04221fcca5302ba049cacf862b02ce223c2b1863f0dbe271419789451821053621b95ea824f294c093813d000a047406a81670ac618ac2f1865111f2210487093550ee2163421f86d925b210cc3ba88fd124a15e40c686dd0c7e05343da86db04e6528c51683f88db70634b1a814a829b001431585e30ac6194447c90e126aa1dc442088f722c2053236cc18d0c56059c9e691fd034e01f46488cec8c7f18ac2f185630ca223f4492872f2c110fe60d380bf817e0fe2221c5ff194d0e46210879f079a545a093ca53245e00142bc96090f6a1b8c111862b0bc6059c2b1865111f6239c47c90e1118e23dc183818d072605bc326864f0c7e1c245e8877126aa597409393cd00fa07d41a189ab2cb6008400981930722227425e87d10c450e4621981670f621ecc1c886d90dba1b6c512866f11d6215426b80c52666291c2ba80d31d1d0e4621987a70f221e3c4fc8ca50722110c4844bd194a648bc00286e301aa54fc1a69635227a0b6ca63470994a648bc00296090dc6223c111862b0bc6059c2b1865111fa2494481883311f243840ae816f0c9e10845db8a990a621cac5e887710fa21f3c3c193552cba049c08f8433087e1d6c8e18eed144a566c4e680dd0e1215cc2878cec97a3001452980d52a7e0d3416d963524fe531a371c62b0bc6059c2b1865111fa249447d88ab11ce582406a8a530c9e1bbcad9922f0f6a00143978bd10ee21e9c3c895af0dc62fda5e8cbd10aea3d7483290850b12068483f932b1d9d2f4631e913b0fb91cbe8cd8bb6865f17d40ae84210f3e2edc1b5949d065d10de3ae86f5077d0fe631f83f929f21d6c37a87190e5e244421b866f0f622312197c15d2b420cbc0c1483b831a18ac0b3883b175a0f4440395d4975b31fc8ea8c5c973713ac63f44c1831a059c2604b7b83ce07841a242cfa75e0ae20a5c62b0352052caea414d831a18ac0b381a9034e58d405e91fd029a0b3c98784c296831bbc2fa963c95f31d348184af7aa66188a57ac44d096d2bce8578302935326a431d90a12cf21a3a51ad57d1735201e094862b029652122a8c4bd1b4513ae5f08c6a81bb46842ac80df01ba201c04344c1a3fa0532236c16723fa28c217cd14105f111ae31592d90882154451a846b08da047c27587730eea1302178c2f129212b76072854d2eed2b060fd834c8ab315649ea4a9d8ee204741a64a9b8a822a721a4c5ef0691176e2ed92449517100c5454a9581a2427252ac0d51ee126ae06a89aa94970344a754a3d975a4e4a511c0d524e5288654f958e93af0c6c54a416b82d6585a0ffc0d503fd272e06a946a898f035426349b981aa506a4b5c23f1581258e11d8a2092c348bcaf6491981aa) (q (ReplayFast.packedGroup 6 0x1f3409a91c889cf1e840b0857b0bde05641b4836b291a191c27389df138213843728c4d0ae636fa4efd45d1b8e51dc1d8836082b31e8437e821502b24d2c4e0429d8f4219f40b085ef245e18ec2bd829d13be43048f087dd2a7a184c37e836893bf50bc260857b0bde05843d085d508fe0a74340867f0cf6277c15c82b1015a00acb4193f2941b2c041e48afe93f30f4460049df8af617bc0b087a10baa11fc37e86810cfe19f4917863b0e5e0da44ef89f9026a54f4b8387bb08a927e60b0857b0bde1e842ea847f24be1a0433f84c10c76168cb0284fb2e0e04649dc49e3839a47ca4efc5ef02c215ec37e87a106d214c414e867d0cf648bc15a83b1058e09c217cc2f9205a40d43a7903685f30be43a9875120750be657c902e853b1c9c26081610bde18ec2bd82f9053a1f3cb3489d722a90be63e7872702c217bc31d857b23c259a417c89d7a85e497a260c63b02c213024e2c7d323c126a605f8022934f2d7420c8aea934b3f843d28fe692bf1c4c2b193a492a309ec7ed44c18bde13022cbd3f50b2e3db24a2d4651ed924d6355910e924f470c59444c18276569a236c4c108da2cd2484c16b0b9e0f72475c19b04c257fa26dd0e110824bec26d9480919b150454d8731123e1d5245cc0130052044c50e489d93ae0c741848f2a907703840728af0900f1864309935722711ece59980bf19291ec6399840f20450bbe17783628f1f1194a8f834c8e5f17bc48693ad2a2a59a2396c62f243204a486d470982c25eb417688cd29ae32040ff88708dc717743bb812928091b6e18490048db315944d24685ab52158c4724653a682438a31fc4150e29047e2b1811e8c5b56b454e92d88adf15bc13846058ea64052197d18f065e0eea300c08d2a3917fe599893d1651023e2bd8a4d0bde00aca43808f02764c822edc34d02260d122acc1870f1a2142277c4ef1785147e1b58db71b6a3f2a277d5a528464812275c82726f5131630c91390d9a29e2260c46d081e2d0a236c407082a2d42235c5350a6e11ec37c42f980a60be222cc0250032004401083f888873e6418a903e886f34349bf43ff8dbe4a7a1fcd5e92a310cbe28794710a210a26afa8652829b4fdc3fe414b81aa454a06fd49b069902fe529814b0bde582432780df156e036c0ae80bf02ce2064315814d19f201f20a6c7c1032e1934345863b0af60fac1f6974f0baa1c3c3ce87991351052e0b396090c9e037c55b80db0ac600142ec862b0ca2240c419851f00fa23e4870841f032e052c0a692192342041463b863d0e4e02f4b6a414d8296059cb04864f01be2adc06d8563000a17643158651120620cc28f807d11f2438420f83eb2afa30a4ba7814d288628d41ee8df08297059cb04864f14a6037c55b80db02ba158c00285d90c56194448188330a3e01f420f94d723de2e640a585f5065e03b414483f90fd230648d0844287f3059c8d08a30865f17d406a8c2917321f04a6b841f01ce37c4b20800f08f2062c68a975a83170ce4a4e414bac12037c20f81670c9e294c55b80db02ba158c00285d90c56194448188330a3e01f48f78b9929ae23f4492818b01da052c14491a1238628c4653872b0fd217fc63791b2851303b420f81970c7a1c9c2da82892da9052eb04864f14a6037c55b80ed1732535c06d841f032e05740b38a2b02961fa431e8727019e5b520c5c0df02ce58243278a53156e036c2b185d90c56194448188330a3e01f48f788fd124a23dc4678573031628640a5863d193d062e3158167195233bc3c8891b23421dc468a8cf6831304e456040dfac1202fc529816701be15ec2f7818b065e332423a8189290e22e4635432f817e059cb048a5301be242c47e892523861cac5db8c9706e648bc635418b81be02fc0b38ccd1432332452985ef017e059c48588fd124a240c41988f7119e158c39a80e50d76442c291875b00f2332c23386d715e9062609e832e81bf02fc0b39609121623e487088c70bc6284c5088a0d1032294c3158ccf243231ac1fc83ff19920cbc08e8139026616349da90cb19964d1422297ab234218040c5818901be13bc006917e87ff02fc0b3960907f21ed448588f921c2333c90c8c6b01aa23f4492862b0c9e470ca54872b0e264bac64b879112361dc43ee860b0c7a332c904950487f302fc0b39609121623e48708ccf0bc6294c3158ccd07f2120c197811d0b1a242c481883311ee233c2b189510e6a039456e84c5274a0efc08243f9817e059c6668a1919910cbe509881902ba0cbcacf8a5883530c7c3d341a78cfe1a143a193688297059c8d08cec823f1ccc9ac40dd8c0a2f0a060c0d517f502fe2f1818d0c56059c05f814b0182158c32888f9108203741e8811f2f3a0ffa08fc62b246a216206ec62b0bc6059c52980bf0182158c32888fb11ce23e4420814b023e06340ae8c5d187e1e441be807d17e2025406e8c77268a047487240dd82ce27842fa818d10b211348d68459023a04d43b881a70f4e1c9c4d340c1829602fc241811f0bc60634529816f02ce0014485880711f2240c4f189df18ba2104419837d018206a406e8c76835302fc529811f000a052c40381671216178c62e837d17e2025447c90e1108218ac5d687b5187e01f42fa818d02ba060c08e935503521dc41e394a2829702fc08f85e3031a0e4c529862b02ce052c00285630ca2) (ReplayFast.packedGroup 6 0x5c93a49c1802e500a4d8c01722b1268e00b8c44933f005c4e64993802e44e24c7c017240d262e00b91e49307005c8dc4699802e1a624c0c01721e524fe00b893e92fb005c87a497b802e4282347c0170d1d00ae00b802a92ef535418793c681cf039c81a4975a02a3e0c141903492e340d480a82871d6525beb188f7a92cf05040a2805325ad007e183801e92bf0c1c1db89d5022605040bb83b692ab2f240b38aee921f591467985471a0108761b1821504392396472955d1b11239618583231bb1238619295ce914f0c2c1918eba913b36e49288d6680831a8c0208233090e4e04b7c47e592fe1f92424c32306163fa23cbc2a10472518237ecfd704fe47c2346c0d524cd18fe804830f207916d619294d48b5f0a1481e8317201115f675c83171d5115267c7830f1f5d131e2a7855b0ac6344221dc0452c7510e621d8439114e47ac21c443d82ce25ba21cc43913390db63cf81e303ce10840b4836c88731ffc21d89e1133a03440f281e7130e10e44d789a907a2283c0cb95fe887310ec4c38559087110ee1c086fc887328fc0b389a0886f059c4be441d913a2a5a1f9c1e503c254bc9b5807c85630ac47b6807c87b3345403e41b18f2e18fa0d3c671275103e63069268811f005c0f292f680531374a9e876d0fb9009663e81671661007e1ed8022802f005c31d8439003e069c0b389b10b6a02fc50988e128f63b2c3ff813d14ae26a200fc01701f2007c0b380251d962e4a012c017245e2934b9b401f9316005c07c80290d1a009400f838b071a0de44ba841d011e26020d3c98b002e0e3420e922f139103e60d8843681cf1e9481e401787b210dc07c88e1002e262c1c681cd12a9005e1ec80f911c2039c31b85b5002e00a40b38a39142607340a183f30839039e0738569034d0fce091818d02ce034400b801f1456026466c80831462388491987272c6903e61ec80170052009400f80bf134652ec31380bf13164a944c1838112f607bc07c43d9802e00a4012801f0a921ffca5d899f07b2426448188fd106624944c5899f01ce10ec39583f3132618f48e1898f0ac64aa221dc98b176e03e21f9c57d08761cac1bc85af130238ec1c6860712a90f663ff8549133e00a400f8017004a52ec31385e31316426447c90e107e60e2c4ba8379070226044bd83d9098d0fce014801f002e0094a5d909911fa249447b911112e2262c073843d0afa10ec4c183f32d4a467c4c080db12aa14ec303872b2386263a2a4c1670f6a28e44248a310c7a1ffc0b380e70c92238405f89b12f22426447b88f911ca44448708549249a27f2424c167147218bc2ee87ff11c2155c05f8651136223e447d90e1115623944248167017e26c40c385570c5e17742be843b0c0e15245158a1308821b749fd48e582ce238405f8b931361212642489fc883b259c0b38954856b107415a807c90af3de47c483191e511536b6d865487fb0a5c15583ba85b7333c664844119950ade15b89e900f906ce2f1938480fb278c1fe8b1f14c62c440ea89f913ae426447e892503ae06cc03e8b2108421ed48ef82db0e56158caf591c30eb6270458b86d710f211d42a680950bea485425b407d87fa2c7c5318b1100fa07544fc89d72132240c45486272ba2520c589885703de2c3a2a6c3fd163e06ccb26872b0c7a257c19f41b387fa2c6c58f854d03662b8a2a6cb1f1636153407288e5164225dc03e942913be23dc06a837910ea2c4488b8bc3162608341fa890f05ad239658d80e50e760ff458f854d2d862392292d0b30a4927e64fc922f03ad27e64f18b0f070201f24f1c16700f9277e1c08b0e93af01f40b38b1c8e2f1c5c44049c587da02c403880ee83d31e7c0b094cb03d1270e8bb8a0d02ce27e20f4c1e908422652440ccfb02ce2db2296c16716d107a63cf864b110254c40b09511149a05643da84c10c7615ec8ef81e90f3e22040b095110f6a477c0ac922f0c76192c3a2852d111923460b38b4707922ca2440c8d102c229342bd85ef290e13043ff847d03aa2edc2108881127d23462bd85ef0f3e192c0b088d1178626563ff81d486cf1fd41b349798c7655a24b9ca3b114f02fc4c347cd8f9a059c4ca873113411f3651f873114651bf64f0816712f119fe7fb8fcd057a3c72297c9c302ce25ca14ec1e5269105660ac857b0bde05844eb4159853a0b740ac429d8a5e0a740ea452f842a0a74273cbc31001138663e83d119a10a760ac84e10f42058410a83690a6217bc2bd948d0d0219fc33e84c1245e440c366847f053a0a341508245039a4c840fe81352a7a00ac3ff83b3017619842668d0b148a22ec0b388031f9d0a7626086710bde15ec0b084e1053a1e84881847f0c8e4d5c06882150a6218ec129834913c61e840b0821506d214c4340867f2d060ec4b8382b689c30b6c0ac43cf87b60f3c1ea8b44853b18ec3e7872708c259a2137c4cd1b5108665c0816715c105660ac87a10d0219fc26081610bde48bc31d857b04de1bf43678219042a1b24326864b0e5e50743e991e1026a00ac3eb829d015a02a46ae429d853a0fac214852e853b0fbc67489c084df05643d0816106d619f49178369074e54f44e241598f4219f433d84c102c217bc917857b053a25840ac836b06d2139c92f93570baa138423f87cd076209ba3e6c6810cfe17bc31d857b26d63db445396690b46))) (q (ReplayFast.packedGroup 6 0xafc77291511ecd0b0e6358e2a854b1e947c84285851e27520a8c9d506460c2c0a88285054a3fa4147c28f25250a9645389d50fae0c2c19180d1142e096415982a518d63962152c7d710da0c2c19180d10462279c42f881501f60404787904f03fa4134161941109ae4df482a428593aa054413cc2a52525054694983230616275450b828511ca0fbc3dd815110da09e47f487d9075e19b44f9862309ee41543a7904e850b0c2c19189d5114e0a143eb905298db31b4191830b1bb531b66c5830f1b01229e4538c6c82a31f5c4ea409980d6054404c406b80ca01aa638cc7120120c347a04c7198e20c347a1874d1e7d31c6805874d200d31be0b48bb888bb4d7422e866321c931b6745830f1d2531ae0be81d6948f19345234c6581fa38225eac0ff18c9215e5ea8f02862f215c6358f39062e3d12635c3152c5514a64bf88e48a07192429444f58a0613d2634c0d5075a046417e4c6798ce3cc41928fae98cf0c841918f6097db156cb57856319f65934487c5630a9e34022a5c90f02ce152a53bd69106d1221e1c080248f67059c59a4591826a00aa217c16714ed009606a80d1004a10bc3d98c67110e0f1c63483eb0c561642592cb990a2d221e59280d5085e2c9c4438c6a964b319c3d9c0bf18d210be51783c701aa178cb3b8903115210bc1f8816701a21ecc06d978107ea2c923d9c0d516460e340b38a6518da05a42f1967711fa2494481883311f243842b180d1020e01e4872811d17da1ecc5db872b0eb607a43d29355165d2fb62f19677120622a45f64c6d81aa178cb3b88fd124a059c06889270e562edc39987b298d303545934c6781aa2e840b38ae495ef107c3f78af687c72c940b38c6a87bf0f8c0b383de98cb3c0c07d8eb0969f33440b38b4e98c7318c63287531f7e3f8415d901e98cb40747de82bb1fbd318e8108fc105763f8a630d03d20661d4c81c43fb87f6101c66843bd877a09aa52bca572c4e2d6a62fc69b22e1316eaff83c10836502a2a5c54b16e6151c5b2454b8aba152c5b04c538eba31469f58656989f3f9c81e827f1d713136b4f8165084913860b3960909c2008a4e4c67b09962722625ce392cb928d63938c028c731e84881427384e618e23a5c2730e9501f651a807c988f09ccafe468d84e61a32622c27327a50ff61fe807c91d723ac03e494584e625124bcc97900f90a7614e807c8e131c2403e459784e6165a61fd10500f928c6518807c8183030403e42cf859e01f222cc45900f90fe61fc807c867f09cc19f4c3d84e6488a515ca2b00f92e361398b8c974b09cc5d24c3b84e6515a4ffc27313fd30ae139947c92c309cc4b04c2784e635ba2f3c5e700f907fe0ff807c93fb27f403e496992d201f24fcc9f900f921c6438807c8e3f1c7c03e4c25990201f2611d34f00f9308698d807c8b5716ac03e482384e6208a60dc2732699305e1399002982b09cc6d54c1384e64f42602c273228d2ffe139954c97fb09cc98a426b84e609aa5fdc27323312fe6a4c807c97eb09ccac24be584e6482a5efd53f00f90ca6194807c97af09cc6cc4a5184e62942101c27304052f4e13996ac97a309cc60a4bc984e64c325d9c2731c312eb613996f6973709cc8c24b9984e645aa434c27310d1130e261807c972f09ccb8f4b6d84e6312a5a8c27328e92d0e1399048965309ccb5d4b21adb201f258fc27321892c761399360963709cca8d4b1784e6550210dc27304352c4e13991d693af275c03e4b11a9c201f2587c27328b12be6139946295eb09cc9e54aef84e64b12571c27322292b86139912095bb09cc9e44ac184e64efa556c2731bf92a761399362952f09cc88b490584e6241253cc27323211de6139877894c709cc5cb42c7858e01f252fc273223d25ee4bd807c8e3b1c7403e4a5984e6424a156c2ad00f90a8e151807c83ef07dc03e420b84e6082a14fc29f00f90aae155807c87d70fac03e4297852e01f214dc29b00f90a86150807c854b0a9403e42a9855201f2067c0cf00f90a6614c807c852b0a5403e428d851a01f2149c29300f90a46148807c84c7098c03e428f851e01f252bc27321510996132807c819b033403e41f583ea01f2103c273040d09a6139826881af09cc06b42b9857201f2159c2b300f91c96392807c8e471c8c03e41f983f201f2100c20100f90abe157807c87df09cc1f7426184c201f2526d4a300f91c9e393807c948f05a492f46399ade227c9e28639212929160008db104ea35ea51dc417015a0ac251cc6370fb91d2e3a595ca934b382413d8e40907b1e94836456da98e20f4143949681cf039c4d2827d0ada406a424c8491ede0c3c7bb4a3583ea0d0a2d7c119077226ac17e408782e608c4a3380868afb16bc2be4a338e161a3a403c94706d5005e00b8806853b005c14e4709802e1c22262c01709890e4600b83909463005cb834a2d802e4ed21fcc01707f11fa600b87e88207005c0814a2b802e2eca50ec0171559284e00b8a1c9423005c53c4a0f802e297a2f3c0170bcd283600b91d290e7005c43949fd802e59924b4c01712d126f600b89bc93f3005caf249dd802e27723bfc0170efd116e00b845a90e3005c438471f802e1c7a2d5c0170b5527a600b916e93c7005cacd49e1802e4a524efc0172c15211600b884489e3005c27849d7802e54ea4a3c017128d273600b8dca9393) (q (ReplayFast.packedGroup 6 0xdc45688b110fe20e445a81311b5e0bb41bb451181aa36c21e2c38313b622742bd8004870702ec195c0d50d590a9e6a98de3034235ca104cd3f0b12353205dc57b0a222b3401882a7008e02ec58e8b1b193a00942b6800505a502ee0f08511054e011c195829500021f4c06880310906186c30c86170afe16042e385c9188a306c104867103ae022c01580bb106e0f141808be914ed0cae2bf857b06561ad43c4432b8a222b34018832a854f0a9c1c185bb0b8a12dc3558031159a1444001857f0af6172401a800121ca1e249f6856d14e600145e283d5165d0e0e2dd85c5096e1aac2bf857b0f1200c42e490e5054e29cc1c182d3063e0c746bb438380620a9c2e490e5039e186430487dd006217248728a730b76171425b82990002270c1c1823d23122882539c57b140a395c53949c38c3618642bf858107820f0c20d83008707059c2bf857b0b020c0c4e18383154631ec1f18123073635a21c1c16707a20e0c55d432b8af6359c6d88d45113a373419581a1165d0a9e2dd85c5096e00c4288848317f60a5400082a707d631163eb80250afe16041818c4518be0c6437d83be97f7171c2e48bfb21ca0fbc53b8a20993b359c1928dcc863334fc6ab83191a91317e6b98e030632375a622cdf51ada0c646e94acd8b8a16ec5608a1b943612da560c24505b914469a980030afe15ec62a82ab0a2207e43c486ac8e0b0e040c745118006315415593532ac61ab2001c5c50b7614442b580030e0a2b046228b6d0d56306c25b4ac18e0a000c0f086170afe171430485bb0a2e2c6c5608047096e1c6c4d14705800614442b586170b8a18242dd8acd0a2e1ac438284b71876306e04a81d68e0b0354382824705b11c1635880350002138c38286e518352b3606a80030a22141c5668af9048e2e1c6474acd8a22141c02680d5000607842c085c50b7612dc62f8c8f015a2b340154c5f848a0b62566d52528d1244600080359a8a09ec6d840038c2e182400187270a2d000e26b848303c216042e48a31159a022c872829700020aac15082ad0af616042e285c70b9216ec95883351b8a36ec34d86fb18be244448a9129115e111c001803504be34bc1cd8d2c959b14442b581d68a23185c2e286090b76143c28884b309622c3c1564a73959a059c5394c8b8af659aa551c18f1545238647095cf061a4032599cd8102a12cc63a88fe516524062596c7d50e025c0c3e4917a965309d47c347a386ba1e8a593c6870e852c9629a853708f61d0a572cee904ea3bf2532cefd1df21d4477b49f195321a624ecc09508c5208624596b3006a2082493c5630a9e2dca44bced70f4a3b720dbcb1f036e2c92406cb85012d1d5e1168d968ccf17242e28581191517fe2df85c300ed14364b59507008e0ada1dacc5516fe14343e49094867f2c7c1da80d9963e2ca406c826885a7063c59341b98a0e31520dbc82300225ac20c7c2d3132a05560aa82d323d505560b38b3305a62b940aa97a5165905560b38b3105a62b945998155267a0f8a0aac15502ce0b4c572863716661014ad48733123e491c59585ff07160e34b26833f15f6299486792d082ab0e4c0b382d315ca2ccc20294af0e660f7c44c8897101a44a4ba586532b52247c39980e1129a253c43d8d392cae0b5c0dc81b702aa063c12f96ff0cce1d5c11682108a3b247c49488cf234e15142fb91c085a72c8c0b382d316661e341c68a65039a2cc42b189d928510b4e0b38c9d1662158c012851d240a5d3c12c87b525d61cac06d942911ee21d4169820d178514760b389f102ce328428e8b2d1662158c0eb87b525d61cac3cf8169285223f449292f5124e25fcb3f451d82ce2cc42b181d719421ed4975872b0a361474af58afb25ea214ca9e95a1124d32860b383e3193a2cc42b196c5166532760b389f1839a584a4e4c673139109de13b89f09173008445c49a798e6269a35dc54f0d75326e9f982b098cb03fc63249bf845a26fa22dc67508b5326621c8992952f0db454b454983ca152251cc0d114711a36346829491d70fac47549cb939610e264ad44b05650abe9b582ae96f72dec21c488f911e10e2590c1e70ed21a3a439c68710e527fe05989fe93bb17c44ee4417882e2c82515c7231455179eaf485e690d32dec434445b802a116a15cd3f50571324e9ab917896c333bc0b38b609923588c7144c8f800236c413e8dc4991b00145a64c81819e32023f3c2b517fa0ac204cc4c90c6a0262292c4190e7614943f34c8b80ee00aa58bc335162d322684a8bfc990b03441db89d5028a044c9d042839af636c41418dc49907215c0968c651c2d32060fb82b898e7100420188ca97ab31cc817485797aa215a519ce51146638a2639c2831f0128ce1418e488cd71c9c28942e7817e2c02005d12910fe0b94173800b0cd6097a4f3c9b10785229e6eb830d1ae521b66908d230c4519b66e08dc30c4515263618a3280fb0bb403e43cf879e0f8c1e983cb164d0ef61c083af86e609e2139c27318a909e665680bf166d054613c815085870c1c87342a5963e1452142c3af077905460a88f7884f31b0414288a704f22752142c1511f2e0a944ea87d7017a0a14159884902a2034450b83070a9219b47ca886d1dca03ec161486d8a565d14617454982a227543eb8285017a0acc50b8549020203f47158ee5049601949f0466d858a) (ReplayFast.packedGroup 6 0x18242bd8003227a017c28b861b0c3201dc44882450d5a1ad45c18c3b214a0c1c00083c3007e35346ef8d6d1ba600dc031403f8b8e17241b4800b09ca00fc6e78d9302620d4c053403f8b8e17241b4813102ce06846538d6306a635a2005c57b1a9634fc6a4803f07360b6c0b3800a80ef185c304857b000644f402f85170c361864b858077051a0a7c00083c3020635346a58d3f1a9221b41cd81732a91040e02f86170c1215ec001913d0a2e01dc14f86ad0c36186414683c300025c2c2e385c906d2040c0958d6d02e634ca095c4e5025607d454f8152825704ac098cb0516aa0dd459d412b82ce329c1bd8c0882071824b8586170af6000c89e851701922a8c0fa810309ca049653781671591040e6ef8dd31a6636541cd822b1519032635a857b0afe0c1c3c44077ae16171c2e4836900ee03540128b9701920dc409281031a91049618683531ac5040e2bd8003227a374c6968dd509ca122c56940c98af6000c89e80c90206049418682e91ba5040e2bd8003227a35b46b88d2509ca122c65840c98af6000c89e8d4d1a7e04941744077ae16171c2e483690c36186430b860900ee040c1a980c91cae0a1c69f817310d903262bd8003227a299c55982e901923532081cdcf050e352203bcd93050e350202fc1e10c36186402682a10206017c098810d0786274c0568ae10ccd017e150804d03c2186c30c85810b8a172444f83c300be274c056867300562ecc570807682070a8409580010206227c54e819f04fa37a4150812b000209f49ba8350833f4dd43344103825600041509375009a15ec001913d02625c2c0cf8df31ae6375c3ed8dff1a7a2f44245817302060e6c55e419f8542043413e810282630a84aab834715b904ae150804d03c2274c0568901155a19cc5d98666821b0344448970b03ad040e9ba857b000644f42e385c9140a377c6e78de10d6a555c3cb970b1a5e395c1b48d9309160d4c558405f8c3618644f683c2806b17142e38130805f00bc6f1827f1a9500366ab82871c05000e00180550af6493c30b85810b92182400680d101aa2e6415587d70a2a12940a4819e801b003401a81030006298c095824700be3712081c0030af6501c92786b703c215fc2e385c9021a1c9c3c4910d068207d487293f128de1b241b488f4806b003400180550af6493c0f086170b0217142e385c90b76077425c80350e4e36a451880cd0c02022c7c9810311e900d62e285bb0972000c2bd924f0d6e185c3048bb3006a2e1c3e7851483bb00342bd8003249e15ac25285c903ba0d040cf41dd800616048ad80030af6493c2b584a50b92067e87281d6801b1ab42bd80030b8a16ec0cf83e90019067e2bd8003249e18643568a4d025717142bd85bb00060fa453180350dca138a086c2970532199201ac57b0002323c8a5803480bf000c531871300aa15ec92786b703c215fc2c085bb191e017c6a28501015a36f401586010a9202ee3a78dc8801b37343d28dc08007186405d800d066a035400183410c121f7414c81e1159a07d409585c70b920da4000810d0b8a16ec25b817d11e904ae30c80bb001a035400183410c121f740f0857f12f617142dd86c9096e05f44b1410d807a03541028daf0c32186c06a825907860e6c08681672ef22cd2086d779192d029e0b38ca6814b07d416e40038176003419a83410b8a16ec00180a7096e276c05240a78d5621a2052c0bb001a0d0419540a39a8a017e6d882871b89000e05d80d500be00d4000800d0682000c30c860927da1f72050c23d15f1017e0018c54805f09f413d8d52801b172400690e50b76171497384b2801b02ec017833701aa0c1c30d8619001a276c6b38db91b6236bc01f805f03ea0a64156800107863514031c39b0342002a02fc02f001a276c35a80030b8a171c61d8b0f0476363c5e48dc90daa138c15f8000801b00bc35a80bb01aa00345d98db11b8a323c14382091a89003605d802f066e03541838003090607d41bb800d00020a341048d671b7236bc6e28d45034200dc2728f57160a2d544588389107204aa006c4830176035401781f506ee011c19b8771060e000c0f0861b0c3215dc0ee825907860284a9191cd1ace347c6dc8daf1b8a356c086803f08660e6c34d80a72dfe21ac44188af001a20241758449088e018c02f83550ec6161c2c284d911d2067c00540a18c32186c06a825907860c1c24180a31a9234fc6a68d53073600fc0058167033e332c2bd8167199e1604bb78abb011600ac05084ba8147186c06a861904b20f0c18380a5070635b46f98dd3034200dc37d839b04be2d1457f886b0712028a1c1c61b01aa186412c83c3060e00ec1c182a71ae6375c1e2c39b00172d1457f838906ea04ac005883487071a6c27286891ead0dde16e8db0805f00bc05d800318aa035430c8609055a1f72104c0031ed104c636a946e805f02ec241838304120f146948d451b9a1444183857b005e359c6dc9163034222c45ac837710722d3409883cb03ea020458443c58b7617141c18a1a841316ec2e28383096e1aac05d8003115a082400180bb0b7617141c184b70d56227406a83c5140922b644e80d5140a355c1e2c6ad08160a8c13d8000870702ec241838313b60f1444e89db0a2215ec5ac88ad169a0f2c0fa838b161122b64ed8377872615ec5ac83071a8a37346b38db922c6)))) (q (q (ReplayFast.packedGroup 6 0x1ff2211c5f50bda0512105c11701aa082c5dc816112cd0e9e06a8439004a57bc4ef435b804a035429442eb804a035433e93572a7a2392105c025142e03545dc8c6f02c228520b1c16302ba36820f8c1f105d6082c06a96cf002645941f5830285fb15cc5c7857484df0e041d341f192ba07c43fa87f101aa1ed4325820b03ee08f417582ab0fae537c49a87d30fb20fac00182fd04de0dac2538c692ea6144c23990e5142909be21c85c30ba22ee44a3816109664e7c137924e85fb054406a81f10d860bac325820b01a20fac49a80030fe224dc5dc8c6f02c2074a0f8c0d50f6a192c10582eb02a203441f5897f06e243ac0f8835b126e19f417e435b86b62ee217ec20b05d60fac06880d5047a0bf417f43e796a62d64b218b5483e3082c17583eb01a203543da837121d61f6411e82ab29be05440f882fd978607520f8c0d50f6a0fac1b8897f0c961f5c0688c692c060bfc5dc82fd0c4619f434180210dd2129c872851309aa07c487e43718ffa477cbcb42eb81aa0dc402896cf047a0f9c7b2810f01a2108c22382eb03a50f9e06a837100a25b3c11e811d01a210cc1f38447804a0c361c0830c88670584211d29906d10f9e01280d107ce0fa61b988de87cf059c01283c7017e0f162f193090fc50ea601283c7031a0ea45e6909921aa490a1d4c025078e525447f437184161f4c012829f11c1082e0a8802501aa2e5c602820b16da1f4c3eb8011064a45b447043258fa60c9401242c38b6a115a0a8c15106e21aa435382c302ce169c1a8c35506a10b0e16183a902c21aac01286a702a2285c1b8867501aa0f1c4d48bc308421ed48ef83af284606f412181a70fb25c2c5c7847287530dc40b3802501a2285405f956082a30dc416181510d4a1aac33a80d1078a074c06a83c702d226a497a879f07510f161b881670586054435286ab0cea009406a80d1100207a4002862f24320e1487088f906aa0f9c1e292f487cf2f3c10c91c10dce25621e2d53d0b5a0eac64a4371910e0dc21d7d20515e50ea606a953d22ea1e4c64a4371804a0dc41d3c38714d50dc616181510cea19cc06a8439004a0344400837113460e14580437181a22d6c0f48b59004a1ddc35386ab16a6157482383211f110c560028b3e86170ef40ea415182a20b0e012830b145d054635382c30d5203443ec966901aa20040a8867125321ed48ef816106d60904b55943b0dde57c4872415181a205441c481d482a30544211802506170bac1c0831482a30f1406a86750d561a9c1d795f1004a0ea41d3884901a20dc440080250d560e9c3538c6d02a20c2c33887f51f6e088415f8f6a878b0b0c35486a70bde4b5a1d7c02501aa250c17f8a168713108440042c3942a009416180d501a220045ec8a2087070e0c7a583271f1d0e0e18983111e610dee4938167121d0dde2a78c7886e30c8c1878b32864b313c19293ab1e6d0d5601283c70d250d4601280d1179e2bac7378a40867b2aec2078ad0865702dc88343198f021dec0ac868e862b0094186c373166d0bae01280d102ce0eba174cc0f02ce2c2a142c3a907560a12173c0c50c6233649a8844107cd0b6ea0790d925f50b367f88e4309163fca0f9c03303e65062153cdeb1bde1d346f6428183c20794158427fa18e188a133cec91d8a1d34763425f9e3241f41658fc884772b2c2a08ac8846f2f54809422d8a9e32a2108c54f0ac233ba104ca9912f5081616981cd17421ffc2ac8c7e833f030c0cf420382b21e220efc7bb16850776676854319dd067e0638b5482e7021409641538c160cf2098c37d04f104ae1c0838506e62fda086c2e7181d040e11682371c4d032604a825280bf017c0648d69064e35fa064c31306223582053cd451b620a046bd40779936018e38586ff0561017e6e78d83062a35aa01dd1ad0f9e1b6201bc065005500363c290f880170b34006800b0af6000c89e86170c12145c4db80370cc200ea01fc23905b900ee006800b0af6185c3048003227a145c4db8575006f099c6a68d5309be3542005c00b001b1b04151400b8af61604005800d00161864304810d285a15ec08686ad0d6a59aa017cbff0541003602883350291002e0058dd7001a009414f88a7061e2a74701400d8016375c2bd8003227a37cc30b860900be145c2e385c91bc600bc00089d306d2365c1a9800d054e583459c400d93a6365c01f8353051a077c2bd8003227a37cc2198a9d001a1a7c3b0803707263fb4444880f10ce221401d86f314f2357a01fc57f0d7e1af47008dff0d56152201dcd9700c2000c10882cb04461d5c70086ed1bfd00de57a8aad1c020b2c6af402f9bc6375c6a9857b000644f46f986170c12145c30d86190b8a09641cd83c305b610b46f687fb03fa099c29a8df919aa151c66f400b8c12017c30c803f0472274c000807700c6274c000823900ee00bc30c861b0786185c304857b000644f428b80a7007600dc0058d4c8077274c11c80030a1900de2bd8003227a5c2c06480371bbe395cae64037807635b46e98037078900ee37d869b0076139440989f4819315ec001913d02ce03240d08d6d1ad20e6c16d40c9ae16377c72b8a0a814f08e44e9800100ee03243564077804a0a7c101934304fe0c6201fc57b0b0200fc028807701aa052203bc03f0c1218643ee80510af616041a0814880c755143ee403f8c2e) (q (ReplayFast.packedGroup 6 0x4b32188cf81062240121f4c02528ee291460943e7804a02b40559477148a45ea1e3d42f0d150f163608a44870700941c18a7c876b009477f43ad82ce58da1d4c02512890b36bc584c901e9096e12d82cc874f17bc9c589de86ab207407a819d17d50d4639e94bc806f010c0548036865b1d943c44151816e05420dbc63d036d0c964cf9264864719f433a899314990c5e2e08c48861f07f479042eb8a02013c58942e1a94e073a16fc18f04090b0e36082ae85671bd47fd42ab96020df459b429fa7c624fa14dc77b0f021a3a14ac2871c110a167ef827d202509ee3029012849f3f7c13d8eb0841701341da41d1866a58720d9cf0b1e02162476f416382c6403a0bfd49d03a1058e4a88eac82570cb479d4103808e2c6a06ac2710e921efa068ce2f0466040a018c7f12b7900964438a2f0062035414f83eb0fa604ac01280d1077a0e1c1c28273021a20040f48163017e00140bf8b4e82c700941428323023a0c84ad082e11f61042e1fa8b4e81ab257406a802504de00941c0810a82530de446f410b80620354085829b052a1f5c3ec87d3004a03445ad812916b20a141919099023a23e4870965d06e60e1421f8b37160256842938162825303541d5802481ab00c4085829507d61f4c01280d501a20f1c0b38129135202fc5a7818d278234140d991e103d2469494941b381a2059c1928272825303440e9803107d61f4c01280d1078e04a40d991e103d20474105925707d1082e0b3802501a22f3cacc8bba8367059c1a8412982ce00c41f587d3004a04a406a83c7004618ac01883eb02ce07c4ab9410b8566221c16f810b017a06cc10583e700620fac0f880d5078e570c0114129823a04a48f083168417009406883c72d8e0b0c08e81a5108223e448583e8836702f406a802501a20f1c4d480bf2d8e34140f483bc821700941868a2f05be221c01882b307d61f5c3e587d90fa6093c068864d16b606ccb3485ef08aa042c28084fb2e92253c4ab8b52836703445ad802516b20a140d9892f070a082c2af811d2b422d4a127c887006228bc068812b0fa60b7c5ad82b305561f2c06a8439004a07a49758323023a158c1c28b0104ae093c1d38c670086522417541b396ba03445a28b5b16b2189c0d942df910e0acc05e803107d60f1c1d482df017e18ac0f8932e85bf009406895608567221c18787d700620acc3e9802501aa034416f83ad12ba0f141f781e9000a0d543bb8bcf1e8a587497a43ef804a03441f443c5804a0f1c05f83c5017e0f9e0f48350875b0eb44ae410b96ba042c5a243ad804a0c8c1d5c1e906190c8e0688b5b16b20a1449742df86460b7a1d4c32514d50c8e1878025070e0c8a192c38700490c8e06883c704e62a0492b8ace861f0094068830f06460b7c090827317262a02191c16705bd0c3e3eb8031061e0aca18bc0d501a20f1c5ac8ccf1a0a26a41d441b38b6206ca187c7d3023a4784012830f04da221c01887d323c2034401283851602568489e8bf907cd0c3e08e8025058604a418642c38fa64784002888716b10a16208802484db04a4002403184da1b043eb87cb0fb21f4c018828529aa325401282c312ee0eb422483231afa2e6a142c26d0d821f5c3e9802501aa0a1418b8325004a3d94089830e864b2584b0e830f861e18fa18bc0d5050a10cc61342858fa61f643eb86c104da00c43e580d1064a07543268c8880630a1406a8031193a0092142c025192a535444f8457065a35ea136c6c10fae1f4c01280d5062e0fbc1d5826d113e00c42be8d7a84db0c5c3e587d90fa60354136828507dd0c5e18b80250fa61b0423988e0862f1b043e9802507de0eac18b449f83d22002142c025075631b4142430f8dfa0c3c627426d94b210cc136447387561a321d6c3ad07dd112606a85ad2cd245d2219cd5912c24f121adc35b0ea61d447d9435b9f561d347d642eba4f610840b4893e85bf09bc012427394d602fc567420b804a03441c0810c83e307c40c68c3883e30b7c575413b827616420bfc7771281058e01280d118ce144c40d41518dee09c2095c7d30256058c06a968f02a207c48d282ff177219f43b586e902fe23ba0f8c1f108661f2c3eb820b0255058e3e587d7025607c4219816304170fac1d586c1004a035416182731929058e0f88433025603441ad82eb1002058c94c820b24b2175424f84490226060c477444981aa034418194b108420752219c64d145d0e9e109824d011223ba175c15101a2075437486c3051f2edc400417fa1ca127ca17818082c717d4477412b8f9600940f887d311ca31b43ec828f0fae04ac64a909508920fac50b815101aa10e40688801236e058c17583a702fe268c8468439235a2724185c111256105feaad86e902fe1b2412642eb82a207c43e987d90f9611241f5828f0fae04ac64a8163004a285c06a82eb0dd21b2496a824c85d71f2c01281f10fa61f6414787d70256325406a8a1501a2200497a8a171b1a05140a8844907d6058c21192d709562e520b1c02518da285c1758163074e2852095c02503e21f4c472815101a22004477830b0dd61bbc09586c70c0d0c2e477802501a20904219830a82c7035437782eb0846058a175c0d50dd61bbc21182ea88930a3c06883ef10022b7c517428f804a07c43e98c6d11ca1f2c3ec828f050a0fba147c0250fa607c414744479316) (ReplayFast.packedGroup 6 0x5d601280d1035e047439382b7019e033405e81750ee21e143c1877d0672200461492f503c628c41a7837b05760d4c5a78d0516b6063431785dd21b620fa1a9c0bf186e2d6215dc2bb02510d3e076899f2a250aee4978aec83c700744ce80bf125e52ea0bac025256e2932068c1d5004a06bc39382b7019e0ac432387ff02ea0f640e5816f0be60aec280915b28f20c1c19c848302ee05f4aff83bb0c3607f464990cb069e078c1a980c901a10d4e343874103c6119411187cd06a63ba470f88b31de50d4e45d80e108790d3e0668a3117225a64a6242bb804a1c9c15b80cf035e05d41ec81cb0f7618f4330850f16fa132caff94732dca0ce418c814881a303442974215804a05e639382dd056105d601287270ffe06bc15b82b10c7a0b74214821501ea1d1c0ba81cf02fa05e401482bb05be059c6168f9e82f31edc0bc87c7184105e60f38ea5121228c20bac0250e4e0adc52684dd035e1ffc15882150e8e03d4327866102ea0aec113802282eb009439382b7019e06bc52684dd019a1ffc15882150e8e5a5407a842905ba30944f8877d02ea05e44ee81e30f9a280a10ac02505ba088c39387ff08520334b6f80cf0ace132492596bf039e455c71b816f02fa08545268b8f22b651e426e8825060e120c861817501de34c46c280590ff1085601287b90f8e1a64555834513aa0b7a0d7c0250e4e0adc06780cd0036009c2c08111042a191c3ff89c9035e159c2648d650f8e0d3c0778b24869f00943ff81cd0f6e159c32f82cd224e11ec3478d9f28110b3671b87430d961312165c3e305a6063c01183ad17424c0c63f41af804a0b2c08880270b02085432389c90e4e1ffc32781132bfe006c15b80cd056203cc16681cf2afa06bc1a78023057506be01287270ffe0adc15882dd019e033461081af13c617c4523434f8e8e0aec172c167075a30b42a780e50cc20c3a166c7470c9e044c09981cd0576008c33082268597009410a87ff0c9e044408995ff0e8e1094abe81cf02ea04cc15d816700460eb46168a82857700943a388031f3e0b4a113c167075a30b445d8a00842b04442c088010f6a2e3c0ea957d0842075c09983bd03e70b4c0c780bf18f9072e69a814282f300943ff87830f9e1e144768747019e03343e3863d067205e40f989e3042a4f9446c80f313ce044421281cb039d08560668133146211fc04482170cc2073416694cc83e719e40be89ca82f3043c0a189df02f219e20d7c785035e05844e58946835f0b7409883690f42278c1b183f1035e059c51f893d144d06be4d0893d131904c60f1821513c5032e25586ee811f0cc4030c131021901064648167017e0fec13c403f804a5e4a01cc025044d00de20f8a0e806309c44c591b28013009402680cf15de0ac2003c025202e00940048e6310c6001c8364009804a462c165907100c23c4c36080411d7e00c46f18de50202419c29581fd2eae5cfc00489d101664ab46f88f9d0cc21fc400792db26fa287424184d7094229248314009804a416c7e382bb1fdd001e01280611e2601041659071000e423c16e8245056d001e01280611e2601940188fc723160b2c83886c100823afc83381fd20b62b047ce82b700724a04a19885510ba0e4c58c887f226a0d5c01b89bf007e001c004906305ca0124822808f05e60bdc62e855b02ce032a030c0250d82010475f80311f8e018407d8e631582009416590711d7e3e7415b803923160b74125906d08e6215458c89bf24d6416c1a78353208a0ec48a24041804a0b2c83889f31fde00c47e382bb20b607f415e8f12807f156c0204031804a0b2c838943d1cc61b04018803f035e3c4c07d8ebf004a0b2c838943d1cc600fc0d78f1300b63e74b4c906d0d2e0b7411184e303ae05bc0f9848309162e742ba41af804a1b3ca4489b5056d00c601282cb20e250f473186cf1bc63794833810101fe3afc7898aa71c6201bc5f49151035e4f8c0b4906d091a1354a7a865f0cb600c4b4544d5804a419c0eb88790ac65abc219c16716c90b2e0129017059610cc360828c886700941658fef05ba08e426f42cb804a405c01282cb09aa10cc83644d589aa138c26c44d5804a1b5c28682b709b20b2c39584d5004a20043da80b31bc657244f28bb7107a4ff483987d12a51143601284d905961cac6f186c105223fbc15f8fc722a22a9c718883d20e6138c40087d10f8e2edca9493fc89c714f452544df857e3f1a01bc02500ca3e741838729064210e47a980450226023c01b82b688e700947ce81d9250207ac831906d1f6a0c84255847289b30094165901709b210ce8a88fc7004a10cc16544d9804a426a26acfc7086707f4164905a85b3013c57042cb804a405c01282cb1e2610cc26a42cb804a13647318f1305b208fc16544d9804a13547898f9d00b600cc26f82d918aa088c26b84e309b22eb4836906310425acc8c1885d070e5be2271c0251e2603fc83344df804a10ce148843289b3009412082ca89ab009478980251d7e135401282b909b208fc16e44d9804a0b2a26ac0fb1cc512ee241947888e751e47a942cb85963f1a22bc6a7164111264c98a3888670b147f74411804a406a1f7d127138a598a1f5c7ff07de075462a863d0f82065c55b83eb17d62f5a1f7c0250ffe265420f8ab72e9e2a5c061890515de1b0462043eb804a107c2e485c716a2))) (q (ReplayFast.packedGroup 6 0x50bc014863d01c604ac36082af148a05541f483e717ea45ec1a580250d8258bc15780f5033a30f41d993dd192231cc54280ff185a2b92095c19901c700943ff81790f921c6ca1780290ace04ac3608743055e29141f386810d9611ec07194f70cbe2872095c1790f9218f41f740e389925a32068c0e3005218f40bc87cf0f9203440c5802512de5924b10812a83675284400418b804a0fa41574179804a03441584155804a0abc28382b081c70554071880082ab0094014864701c618f406882af05622914283850b0f924254b178155187a0ddcaca875e829703fc0d940e3932a009406882b100521ed431e87ff0f9e00940f982af07d20eda068c6c10053009439382b705620334067802901a200d407187ff0f6a29340ea81d702ba052c21c817923be1e7c0f4820327060b743a292a707ba0a7c5c7417983e65b2c020822882971ed431e814b068626acb2d81192d4d052e1b6839105b9038e012817900e7009439382b70052034403980bd069a009452687a901c618f41db814a81c72f7c03f815518fe038c0e681f281c707c48e88ba080ff00941db4073804a03440148727056e033431e87c700e601fc40081cd2aa65c2c1aa407f804a01fc3c2942f060e01cc393821504461dc40688029056e02f40c58bc503960d0c0f380e2839716c419e940f05b6236c301818d22c2211c66940e3804a1f1c01a80d10e4e0adc06780cd09ae038a0c5c02500fe50bc18380730e4e085411187c7006a034401482b7019e033426b8be3111e0d0c071c1cb0316038c4dd961881c718f46f680e3039d062e31e8d850315072e31e800103170d54071c1bd17d62724abe818a80ff009403987270f8e034401482b7017a18f4012814b083a25fc89181cf037a2facb704073804a1c9c0688029056e02f431e807300fe038c20e814b82aa0f8c63f840f0295038e0f1807f804a01cc3938215006a034401482b703ce01fc3c28801039e033c06690af141e28c44d5866121761bc45be407f8ed25b2c1d781ce80e7009439382150f8e00d40688029056e033c05e863d0596079c3b489df00fe25fcb659123075e568408c88010a6235943278647215a19843a381ed13925c9c18c8073042e089c1e480e315d101fe012863d0e4e0adc06787c7056200a40688035042a0b2c0f389df019a135c3c2959f264e200492581cd0be61d1c0c196950cc2092c11f818b2e4e0bbc96981cb06b62a1c12f807f1fe90b2e1a182cb100108a6012822908863d3a165c025083a0b7a0c5c76903150ace1c5838f14d508d6600816715fd072e7d28ff320f6072c7ac422984523cbc1898f8c84530c9c7a442038ce219f4101421783da01cc0b3840107922ba20f6c3e3059605542db926d1741062e18291230f0627c203fd411122a44949ed8f631eb608d40ec8e25045225ac79a405f8dea21ba01ac02501a200a439382b7056218f426b805f060e50bc03f80350ffe1ed421087f505ba088c1a189ab2cb6064c5c7862315865b8427d837b03163b8478f8ef71dce26ec479418b9f4e062c5df8fac831707b442f881503163fe41629086831750441598718806b009403f872705620adc01480d100be20040df81fd285e223c1a1834d0f061f1c39382dd084a31341ac835d0b5628c4b8290bb006a4cdc125816a82e3329465489ef195d01fe068807e81c72d2c2a780e317e6561a02fc0d100be01fe8f981d480e707c4039807f0e5a16945a2942b16b901ce5dd83d115d5017e012864d01a200a439382b7056207f40df80730ffe1ed421087f503e62934b6595c500be0dec561838280e7009439382b1056e0334067843913c20fc40688029017a18f440081cd02960094400865f039a06fc3268439190a1074039897f26ae1a9c4e48b2082970b4c0c783e31546063463f92c11292252c42092fb000a21640b88c7480e700944008661039a06fc31e8c85083a1f1c4bf8beb2e0a5c9c172826e806b5a5400e8845006a586c03940d1804a1c9c15b80d1042e00941ec87850f76033c393814b07760fe41e0861b0c3e065c170835303164c945be4217804a0f640688783005257dc3dd872705620adc06682f703ce0bcc17683b314620d5c0eb81cf0ffe19842d5970505ba5a544ee8b21042e2fbc61682111f9e0c3a1abc02506ae034417b87bb076607543ff884285ef03440f1c0290685072e4dd93da83331ffc3a3407388fe175403986d481a3009439382b701a206643dd83c10872033c00d89e705ee072c01281e306af5d3c0e6880083c700943dd80d108721c9c15b80cf0036279c0d7c2f7144103461ec80d1039e00941ec80d10e4e0adc21c8a3100520ac40f181af0be607521a9c66103a9078e01283d901a21eecbb381cb932a10aa0d7d66d05b905d60128321063a3e6a068c0250f76065c62d4029804a1c9c15b80cf035e03443268175087205248b996cd00520f640cb89c92bfe0c64b724029804a05d439380d1056e06bc0e581f3019e05248b9821504460e040f98029100202fc1d54029804a18f4393802903e6160c26b8b4f16b613841e887b503d2293413c915b05c641044e78f8a839707348b94175804a03440d78727056e05d40f18a31019a033c4f081cd004a072c0a183d9068a0c8c3c389690f862aaa15dc0050c5e12120f1c0250e4e05d406881af056e033c5bd81cd0395) (q (ReplayFast.packedGroup 6 0x1e1c0fa8969133653bc5b0401f85a22f1c1ce8169031618cc192864f16a631d44d4801f07a233243dd8197240a106c89883ed0a2218e426342e985a20ba45e3439d83160b445e38365839a32941bf8ac6864b1ffc0c542e9839a062a168c18b05a21ffc67a42d18f1a28dc5a9418b84322d4c0c58959121623dc1688ca52b5233d4174832503d247bc6788e6f18e90c960c58b9312b10ba60c5895904322d4c48588f72222425c66442d184322d4c0c591dd12b108d60b3838d14d903a60748524843310cc679419182ce2d845b2821911ee06445b38235168e107440595a4846b059c5b08b65043223dc0c88b6711fa249448188a911f221d42a58bb70e5657ac04e8be70e561ed41c984210f3e059c4c6816916c20f2c4688a9903ea069c1b5853107ea083419289fd05a200a45b1839f073a366c5af421982ce2d942a594288323059c8b08cb712a6036c9028b46821b1b842b0964e813b0274174810d02ce064458682350d0a086211ac10d066204340b38689021a059c11a8aff03de1a3211ac10d02ce0644586809d05d257441c08627161248bc0c74191832202740ea4191821a0cc40868167032229845db872b09de043411a83f508421e7c0ae809d05d2059c0f48b09213223f449291c305ba2c0c2fa851e83230e34086c09d05d22c040868b81121623dc8888191212e08d20c8cb01013a0ba40c88a8f085a18141b291ef17e239bc0f48c0c885b2c0404e810d1702061c8ed82e886cb02740868b8105d23044a698b00832302740868b8102de2e4a04ec3650cc206440b3842d0cf205bc04e89b305ba3932216c561180d0d9621887bb0322059c1b28b81032e164c2b484750c6e14bc16e842d21962fac0e280eb0b02000c14a85ab10460a0a216c42d0322059c39982dd0be21f7c3238c090ab64e3c81893b108aa2ae4a6e44318322059c2c98569085a0d945c0867902de08d40c682dd081e2f845b88949108210c4604855b271e48749a3925b2afd10c62b4964d219649543938431038a50cc9f88c628b2706440b38c0b0a9e10b439887df0b2630242b5869288631c9c0b391ad0a8230342188b6a8d270b743a390308b27135c2c943658cf205bc1b24593885a06440b38c0b0e62164c3ef82dd0e8e039475b8c351e1119e6216819102ce2a3c3c681cd146e2e02216c19102ce1ffc60841918d2a1a64530842d160a2c043278a912f4a2c1c20281cd0f1a1f7c2978679127a21440708b0307020644545964d2196063c57f82591c6e2194baa94f700ca0bb43dd856c885b2c0434486ad0ab62c043ff8b0d0f1a135c349842d0702063c917871524de4874583894d0dae20bc49646ad96021ffc58697b916051a661c68b008d2b1ffc58646938ffe2c343c68ad516011a361c08afa8d130e34530468196d60fb233cc60506f22c02334c89b07bd199610b81f109120d7232dc043008e0ae231fc54f16ad18aebcc94508c0b2bf40b38bf6860305840ad83008c032d5405f8880836f056c099818282ff18040db817f14c618f43e78603963e145a0dbc7cf057105fe30087d1163e06dca178a9d0f0a07ec1f987cf0f8e028c31180d9032e05fc4d841b7836e18063e782b48bcf07840f280288b6f1cf439f89e2864743ec15b41e7963e079a0bfc51702fe4c920d9c5710365009601283228b6b0094550427b804a09ea142c0250509169e01289108b4b0094a724281804a0a022cbc025166101de0128076814f00940534283804a0a0a2c8c0251fb909fe012827e8b13009434a4063804a018a2c3c025190116160128c8e8b070094542457d804a28ca2bbc0250fcd15b601289e68a8f009451d40e7804a039a0b1c02502c508de01282368a8700942b644c3804a130a2a0c025149914a601289748a4f00944af43f3804a0fca288c02512f114360128596865f009419744e3804a30fa167c025059d13860128ab488b3009422c43f9804a0fe226fc02517450e9601283a489b30094a6344d5804a22f2263c0250bcd1316012918e891b0094aff447f804a351a239c02517c9110e0128c4286530094194443d804a275215ac025056910960128c28883b0094ba74417804a105a1fdc02521810ae601282b887df009495c43e9804a57a21f3c02508390f1601294ce87870094a2e43c1804a3e7a1ddc0251b8d0e8601283a0876f009464d43af804a4e6a1d6c02526c90abe01282ae875700944be4391804a37821c1c02520d50da6012905886bb0094808435b804a1f721abc02520d10d560129018869700948374319804a3c52189c02520b90ade01282b685630094158430f804a3cea17bc0251b610bbe0128db285cb009480742db804a415a165c025207d0b0e0128f50853f00946ee4295804a0f0212fc02520c908a60129014844f00947bd4217804a404a10ac0251d5507c60128e4883db009478641e7804a0f0a0f1c0250775072e14a8e508367131c0ced02f004a404c1438eb0814700940514199804a25c20c5ccf3017e2d4a0a5c167017e3402014c02902960094161414b82f21f2406880290c7a1b041f4881e825719840128029058600943ff80290c7a05e43e480e30f9e50bc27e850b036604ac0c5917b212a529c61e86c12c5e32440de8199029600120ccc025037e16c49ee418b804a0f12095cc13039a3cca071c0250ffe05e43e487cf01a2) (ReplayFast.packedGroup 6 0x49e00580350ffe007c50c82352d5e018403d81ad0726010413c87910c3e064c0ca81270f9e0dfc1de8b7b04e607cc0c4802b08fa022429d85350fea1cfc2ba84ff2ae2096c39341278c3e183c00f85e50dba13543b887a7127224943ad872b0a6e541456285e700522824015400b8ffe00d4b57806100f606b41c98041003e1b743da810d127224943ad875d0e561c4c093800b0326071c26a87fd0f7a1e7418290ad0742412a005c127035a0e4c3da87ff006a007c36e807b0082018450c82352d5e043449c89250eb61cac3ae8713026206442ba82fd001600a20c8c127035a0e4c3da87ff006a007c36e807b0082018450c82352d5e043449c89250eb61cac3ae8713026224ec8d380ed03225c5412384e100520adc3008f752f3253644d58b5b07a207ca0c8c0410dba07f483a4127835a0e4c3da87ff006a007c36e807b0082018450c82352d5e043449c89250eb61cac3ae8713026203ac09385e52a665b241488c33037a06442998ecf1b52119cadd860083230bf40fe82a6826303ac09381312d9230cc6e082f92e62071c17e4131850203ac15882b503ee034c516863d0b02064c5f54127955a1b042bb410d803e286411a80eb2d5e09e43c885e50dba0dfc3d38273077a1dc40f9818916f628b42c081930bb60bf45c781f517fa1b040cf8eb082170dfc13940618ffe00d4030807b84021ffc01a8bb70e561e7c00f85e50dba192ca1c8929118201ec04e86ef05ba02140868dc11c9e119c0c0407b8e5650e449491a71242438450c82350e7e1cf40f4879f08420db40b483dd2d2e2d6c682921903e60f344f1818900f500d63ff8035003e06b40b3812706f2237c5db838d14ea1caca1c8a1916e61cf41c9810b123e21d40b4899d0f6a0e2c1c0809d031e2f0c298820d0262211416b81890ff6036c51e41278ffe00d42108128806b09f43da81ad024e108400f855d07e217940b3839306f22cfc313923f11f243845918035079648aa01ac167167e007c1088b3d0bca0cc43138167003e07d441f965b0c5a2cec5c78541006a5b942d7412784fa1ed40d68393003e0b441e583c9031e15741728627247e23ec47e88e7124a049c36e85e50aba0a2439587fd0f161e643d383310ee20642172c16714b62edc39582d591265a5a168c01f0dba06b41fa83690dde0de413e816705ca2f6459f862712b509f600f81ad0ffe09f41c982d105aa470c3958bb700810b562ae85e518a10b460ee82d105d20da437782e517b20b52174c42105ab2fbc9178b2284fb1ffc0b3837911be07a413e42d183ba059c3ff87b5035a007c1e4818f245e246438985e104fb0e3453a41dd8dba007a0d6c7ff035a09f409481dc835b06b40ee8bdd0e0909f60d6864f003e0774b4b88fd124a107c1f4827d031615d4b03841f07d2107487785cf0f321e7429983810c161c3c58f818f13c625ec1fd427d82ce5a5c47e892528720de43958bb714322cf20d6c1dd003e06b410cc1670abe500447e892506f22cd45db872b2871084636e851d2b01077640c801f03ba1f040cb841f0402073456b96af042243bc2e382fd0432286411ac14b16ad086620f90ef0f3a1e642e781cd083a065c56b80b30f82062c29986010c161c3c58f803112f614441fd877112662f12108c6dd01b61cac50c875b1252469c4189697020a2d6c68080c503161802100c7ff03ad07765a280bf035b1ffc5a7419183ea29520c5c41f032e1f045c784c9156e171c2c0857f174e28b44cf852b08b502063f4801101a901ee516893e80971dc451c401f803e059c02583791671012e03d81d7003e01ec04089590096059c5b387b525d61cac21082190ac650a447e89252bd6027448188a911ee21d40c8873f0e7a05a43cf898d17860f741068185168e0fd45f3961505ae234406d89e3184624fa0c2cab72a061072040c07b0432158c00f804b02ce2d9c1bc8b39071a10345368b47070247bc169407b803e012c0b387ff16cd012e643804b003e059c03d8b4712b2007c07081670ca62ce43c6838110a22a2c0c7818504b20bb4246404b839a012a03dcc870096073499e8958809708d400fc2d1178e062c00f8c75070e0734563401f803e0c9467a82d1178e062c5a9804b16c2039439d808104225b7448f91bb0f1a56cc0d68ca500f607bc4a68cc910f6103cbb182d503ea096401441ad8e760394b6e891f0eb21c4c31a84151116253446a887b0a420b5425e8259025644f40fa81fb0a2e1b0413e8ae1088502061928cf500962d8439d80e505a22f1c67681dd03624ddc65288d5129a01ee3c6920303de3322025c04b064a33d41688bc703161e3403d81ef06c901ee00f832519ea062c5a98cc92ec61c9c4768c030ce60804066827102f1012e5a9801f19e20b445e3818b05d20734563812319da03140d6832519ea1ccc28d862f0f1a4b84a078771009630c416e86c117bd012e676801f19e22d4c1688bc7031607345638123018a0c9467a87330c5e1e349709481088a503c3ba87730bbe06b41838579145228949f2804b25963ac47698e0b05ba1b04040807b03ea3a3c19481eb0d721b3c42a8e97086a19bc8be87ad116d0ba6330818a803f2d4c1748ac705a22f1c1ce8169064a33d40c58a270f1a007caf981ef15320474664818d24065d8c2078949129a2104417887b124a47f41c78ced180e))))) (q (q (q (ReplayFast.packedGroup 6 0x31c15a8c4706b62a7458f826903ae51440ea81971c790eb658780a6842b26c43808214867f1e941d642e58012007c8a093ed05c906ee0dd833e878b37045d242f785ee0ad21e1c5ed0e950ea605f85b102c50e9635893ed2e0630cc2d2435d8a02446219fc1bd037e24fa190c5c929d90c3e2968cf685ef031c623835a83e3153c2ad81f102ce33da063c0c70c6e18f40cfc55b0ac62202063c2f7017a1f5406386c10571031e360863b0c7a493c17b87d50c6e031c3e8830e818f1834307863d0c7618dc17b87d50fa202f400481cb050e493c061819f19c6031c07d83d50796150c5958b491e0e20dc9d3430f817a030c6718c6b0a850bde31e8c550c6e1b043ea81d71d6a1894307860b03661c5cbaf80db03aa541489f8ad6850b0a1481742ef88560bb421442eb8c825b4c2dc42e98ad2007a16cd299100d08c6759903509ca409a114c5f5003d0856347898105d107c62ad854f16d1077e323863308a906e65738167175d03c6400800b0fe6126a057c2b9056202bc528857c81af065c0ea40af85060ac415c80ad285e077c48c80af003e03c41e2848b091214a411b81b90f061df485685490d8a035c87f41b985620ae405681df074a3152078c45b264e0e92057c2b9015e013c28640af87520ae40578c5481af2e9c3e8833e815f0ae414180af09ee15aca5381d4815f0ac431e83c281571b7429440a98c4e4a8a004c6c1001102862f38087810e1b944c940878cbe45e44c940339006059c6164009842a0024019804f0a161abc8a58c1701ae02ac0578c1513260f1a02dc4b7003d00fe680816716e500e6a38802880670854019858308820024352803905de0bdc2638b2c807308540198441171a002435285830152191c33282f7003e565459681bd01e100ce00481b904290026004821500660134570400980b6085401982ef007e00e405081f1003e002400380870a0a15942b58bfd03aa075c055909503fa17d43f796e721ee08a2043cc550429016e0048bad042900fe0198215170e161201cc215006601345c38ae1007d00ce15882150ef20d5400380330e9a14a2019c2310012085462a80390d9215f41dd82830562141461589ff076a016c0568c27061e135c00382270d3a00cc175835d0642587c043885d0906460c22590ad09b100e601c824d0139002610a858305b2315457080092c9a2f5a16cc01f0b06085416c8664896b264c1d2445b809e450422d43a58c7a0d6a020c04102c50b5e3ea80a6842b137c10a82d705ee0e943308bd30b121f2426384f485af137c33083a5056a02cc10a817f0c7a077c1ad4215874a0b5c15a8aef09be14f455684b5042a0d5439980c30f2912d615c80070ffe56941f581d70e2e25842f196db042a1944063819f1206346459d42d7874a0b5c17b84df0d620e949f685892e061f5425a8700898f06f40ea44b5837a0d4a222c80108871ed41ad422988860d520f8c1f1088a08a2239c33f08e5123e4eb88f488d7085c3a78354846307c4118822688b72c4c158444589160d72221c74d0451110625a85b5003d0f0e58f850e814f0abc1e180a7174907ee01581fb135510ee1518512886b568400f443384e20ada218c58114210d961f6890f145a0d92132c475003d035655680d504ca5b22064c6d70dba032400f442d87160272025c7a70e26012a211c6d70dba4b4400f441f883a43ec8d9440d8be2007a1f6c55b0ac633ea1f4c26304c213c21d0c59f28f230bc2119398873f08f4b8a82b8873b2f2c0b38af0869704f4ad1430986960c7c184831d2116414426e8f6286cb243c86596ae86632dd40b38d02864b17c423a93b109d50bf61c983b684a31e3412842f596ba2b442aa90b084a31c8424284411592048c5aa422f845e094404e42e985ea15b2172c9a50916164216bcbd3055d0b4608888d8859b15ec001913c854f290c04e428b8ece1db41a3422b84563ef213ec4b5003d096e5a58167199908463cf816924b1026600f8561013106b604a801e83231ed4b2685b70a81015e21d8056826318d42f8856b09723c8456d8680825b432cb2681bd026102662648567003e02640418d371cda04b4170812b286611aa0a5c4750ad217c486190fd104e185c26787430d961b0c50894dd0876560a098d0cb01d617c426486350c8e04c42288da32b2a30f4067413181d6132451685810c4627241664127832e106c8c9410d8992042e99c801e81b30f540c7407b8dde0b74816406183ea095a01acbef021609e2005c7b50ffe00d403d8061001622fc49c810d006a1ffc00f86dd00f609e4005837f04e622ac49188fb0f6a06b41c9864b024e2b5c3fa96972d5e03645ad8a190e26052c0c895330261049e3ff803500f609e43c8801f0bca1b7400588bf12721e9c3b888ab1246135438980d9ad5e1d72005c7ff006a007c2f286dd035a0e4c32596af143208d4005812703ca54cc098860f0c36064c0ca80d90e9214dc29d9505158a119c518848f087e2fe2098c7b503fa1fd4ae29504824f002c01a87ff003e286411a96af00f61b743da864b024e04c438981910fea07f656b81d6832357142ba95050a72182c30b85bf0ba211f423d835b272a42b433f4131801600d43ff801f143208d4b57807b04f21b743da875d06fe0ef4490892904e607cc46391a715ae48bc3fa96972b8a2d6c4cb828b0c01) (q (ReplayFast.packedGroup 6 0x240248003011a013602682ce811b002495a863b0691013604a82dc8013012403c843f0012029c02691190d66051403f82d31546063c63d8c772902156cad8404d811a0134004804900060b74167408d8c7615ec0538439009a002402480b109520234a1380b70f760fec4d8845521da188c15b80b9005606bc93e81ce816f013402480090c7602c4a13808d0952029c05b82b708aa3dd43e3939c816f18eca13857b087202dc06b802b0ade064c0e740d78c76509c2bd80c78f8e0caa05bc63b0af613548d78d590add02c6026800900921184946976d175619cc1fd8432814f01340048049000650bc0538461251a4ad428884d50af618ec3dd976d175602be2b782b6814f002402480a722321e0c06f8344814f12a402680090af6168448c87850f761edc5bd8a551326291c0e7404d8cc6345c0268785285e1264252804900061c8c9f4800927de2dec4dc80a713ae4574055c169039d029e3e485ed00061c8c38e878516f62ec4a178455015625ec18280a7033e1ffc0e781f1145a052a053c78516f62ec42848003285e15ec47a8bef011a263c4d883f90656188c15784d1047e5c1436a898b014d02aea1785ed08aa1e145bd85090af619f43b5915d170a05b44c781950656437c93c81d70ffe07c45f780a7985a420c3d29088809b345c24c80490cc61f3c0268a20814710f42938d12809b10e400189d7284e4574ab689468013012400181e1059a493c8a085ed0932002402694271442275c8ae89470f9e55b2050c8a32c5101360f0942f03ea123c4064039871e0e2c11d4009801200e48a080490d6e4fa4927804d0f8e509c2f68454809b002401c80490d6e4fa492780032c5231ac9bd8f75274207d47484009a282493c2f680490d6e4fa416681e1048a2dbc1ad942f0012264a01cd14100921adc9f49413249e0b340f093ef00721f1c3c28a21056a17b4a17832b128e497c14d80418e160be201cc5ed03c2000c1ad96290c26264c01c8141021e497c510403983ea002640687a111e9000e3608009000600e415c8b0f033201345cc80a30142493c3c287a50081028e360800300720ae40268a630d6e002432d896113b10286360800300720ae40048b0f03320ad406381d70dba007c2b582a4809b000c3608039056a031c30180090d82000c01c82b9161e196c063804d040e02841e1809503ae43c40f8866103390286360800300720ae40048b0f03ba0662026c0030d8200e415c86b500061b0401c82f680833ae42088287207900e601c80ad187a002201cd42f0012000c36082b1161e161406380e70f8e425461e40038072000c10d40398f9e1b0401c8041067e1692001c0a100120134081942f0d62011c10387bb0d8200e41f980c70146000c04a808d246e0b844d8802b05e6079a051d42f00821b0401c80c703ba0f142d240a180120134081942f0d62011c10380410d8200e41f980c727da30542d385a5042a02340ee404d8d8200e416b40418d8200e400480c7075900e6a3880090d82031c62a80290a0e142c27e942f04162c3c001801f0c3618646dc8dbd090e19b2004c04d18aa0024026804100710026050804d0082002436080af056202b40518b7f01b2013c92580a70ad608dc1bb83db0c7d029e0638041009a1b042a380a1015e0ac40568b7f009e1f1c3238283182651ec248801f215a02aa051cc55009902860268041014200e462a40a181421eec02086c1018e0a0c15883bb01461c3c06b86228147010436082b107760a0c05080c70f7609aa050c0410d82028400480af079d0286026804106c200a462a404d80821b0406380a70571010602680090d82028c15a89a50f9202c402080a11906093c05b81c50a9e040414a816304b60e5c74e40a1814243fa020c0b1009a1b0405182b50f9201042d380a1171e02dc2b38800816f06f464140b181461b0402682b50082028400481d50162159c264824f1b46073c2b08a63003e4b44867964c8163075433080f51905028e020804d0d82031c05180b7180602c41ad866119061454289839914be131419b8b98816f028c02686c10cc22f4c64140b1808201343308b6a81472004050c041009a1b0406387b50ffe05fc1ad871b03aa002c00181e10d62262c32581d702ba17d42ea84770d1e1dbc58b94508083013436080c701421ac49f697030b12169c38080a30ffe01042638c828083028c3ff80a1009a1b049f685890b4e031c35897030e021c0c3e48bc90ae247b41a9819725d654a402040a38146028402686c127da16242d380c70d625c0c38087030f922f240048353032e02c42b891ed14ae54a41d440b18cc2028e050804d0d824fb42c485a7018e1ac4b8187010e062f2464180b1037a07540e7865f12c20b949278a932672281a050c04d00121b0415a81cb01422bbc051819d02023ad43a78eb681471984400804d0d820ad405080b30ffe09a2050c04d0d82320c33082b50142187c05b8ae323d9028602686c1190619842ba81b308ea192405182b5018e2474239804d0d8243fc641404d98aa1b04a17804d0a0e082c0018dbd0ac2007a026d42f170e1b040638585009a1f1c644404d818e0d6c3da8285003e46b402680f90ad62002026c7b5009a1adc531835d01422002142cb870d820e94280856105090e96063835b0f6a43fc07c42e585ca0e92134c6c10572) (ReplayFast.packedGroup 6 0x20c41f680c506fe09cc0ae80df169e036406340dfaaf22ada06cc18d2eca567a064c16703aa032439a82350e5620044b980d903ae002c0ae95110f3215ec2f68475010e193400187b50b4225ec4c583510e1e5b8c0de868a81b3059c0ea8601018a0fb4064872b1002002c39a823508ea434c05f809906e631f40eb815d01b217d43ae86d70dbe027484f8c192b3e589406990ed112d03660ea80bf0132059c06f874d0e26059c0ea80bf1a0a1804062872b1002002c39a823508ea434c31880990f2219340ae85f501ce036404a800926f60b7411840e782ba059c05f837318fa002c23a89730c9a039c29d90fd0c2e187c0788ad681cf002c3da847521a603b4544815d00161e443ce80e70ee2119415d811d2b3d039e00585f502ba000c1be809d03ea30642ed802a81b31d3438987b508ea1cac25b9133087e1c843b8835b0c12182c2ea853b0fe6293c9d9826705923a62064c19f25861d6c0ea809901b2059c0ea80bf10021ed448c86df013a000c0fa80990192037e1bf8ace81931b7c04e86d702ce07543008801001605742fa80952b3e0324988811d041a031421f935d21da494c33a8877030a295206cc37303e5035e3508322818f0df460740b9841e5b04ba3872b2c9a00fa05ac7710163000c31e8727088502ae14882a1005102660558167016232bc3998099000627ec05a872729c628dc0dc80b7195208b43a380e517b620a448f86bb020a46ec03c80bd0dae04c205bc56b025902d604c85f102ce02c4657873313f6329c99180c50ab606e4a6d8ca90ad211d40a581c127623b4c6a891572d024962058c7ff0157059c46f8279183e06e204cc09903aa1ffc04c81b902ce32bc20c80a7927a007a04cc167001609e4657873302e2073400f8167155e0264a1c8ca712520314418833a814315ac00f404d8f1a03a2020c003132625ec1ad403984f6001a00bc017249e45042f680550d6e4fa416681e10012000c020849700722dbc3bd87850dca08f44bd868f193250bc02682970142175405380ab0c3e1bdc38887f1277a0d8c05a90b8815700240f080552282010401c8b6f047a1b94001924f0ef625ec35b868f0f0a3264026829727d2005c24b80a10bda0b34a1785d5014e425487690e9297a02ac05b82ff06e202c494c40b786c62882055d24f228217b424b82cd285e175402a81e10fe61e8c08d802b298a071485c40a7814e12343488294814f4d1c4d840a1859a50bc35b8c99212a078402a8947144101369278039228201045b786b703c2000c372942f0f0a32643bd897b13d602dc02a93e9059a002415a8c8306560a742b7804d00da0454015404da49e00e48a0804116de1adc0f080030dca50bc3c2805527d232643bd80b712f60ad414e868f0e1e1f94166832b0ade00244f58c83047a125c00b85ed0baa01343ff914100aa078405a81d2809b4ef40ed83628073010400b80550d6e4fa48a081e1000600e448686e513260d6c38e804d13d22882026c05522821adc927942f27d2005c2f682cd0142129a01cd24f00aa1adc9f49629008227ac05b91410bda0b34004800300720d6c1568c83000607d4a1781e12c7a01b4026898e8073000c0fa9141013a01044f580b7002e1adc0f080090c3a1edc4c989cd0d924ce401c822b144501060f086b7249e01549f491410bda02dc00b82cd0012029c3e787c7015645e414d80410bda12e42e5909525fe0be487497550326074a020c041056902ae053924f0f0a45042f68017059a125405c8a21015650bc2ea40b98f0a43fc3cf8a20814f078435b805527d2450405b8009014e0c5c05c835b13261b4412a82a681730784001871d131643fa053d24f00aa1adc9f496292282005c00480a7018e19840048055249e450435b93e9002e58a4053942f018e02e440040c7800617b40f0917914560cd49cf40b9a49e450424a915d0006015435b93e92c5207842f680b7002e002405081d303ea0cd40e1809d14562e9c3678a42814f07842f680a6816f0b7400182a3002e493c8a085ed00aa1adc9f482cd03c2002412380b721da029e1ad87b51326029c40040b78006091c0fa828d05420a8c0f0962904022004a7a9755016e174451092ef128e05a414d80f509a502de4009755285e1f1c2f680b71442497c14d88610e22187c1d59647052a45a4a9040b7a9ea02c632780b105a6063c1f18c7718fe06d463c40b1870e09bc1c0802307a22aea053c66122f1005e92791410bda015435b93e9001248bc3978017014e091c99084b90cc25142053c00900aa0b3492791410d6e4fa400b80a72c5217b40f08183293a17340ad802b018e02c415a40b5837606f4a6240b18f8e0e9a053c7cf2c51021e325879d0ba901364e080b5078d005e0bb924f21da48bc02a86b727d21cbc8a085ed059a0784001804d048e005c4f5835b0e3a0ab4a1784a713ae262c40082df06e60e04186938f194d013692790ed00aa1adc9f49141059a00240268003010e0a8c2224087a45e1cbc400844300061c74b3d81e1093e05dc2f6942f1002262ca989394809b48bc39781e100064b4416f81f1009a021c151831f29e1021e1ad8661010d013654a86610f4a0e0a004c0490012013435b924f22824fa491780950e5d02360ba8f3106360b0a026c0090092023494687cf00060132046c009011a198c0be91e0811b))) (q (ReplayFast.packedGroup 6 0x264022816500f202540e6800502ce1ffc0f78047003e020c17a8123067a24f2023c009000617c423a8569064a052c2588a2d10c6011c27140458132025402b800d039a05a432693e727ca39948468045012e17c423a8143004e1604508948d0f36000c31b81ef12f607d4057400d812a0734006408382ce00147358ccb114a33f2006c09501ba002c310805701b2003404180df01b2003416881930286014400a8197032a015c04c9527055e1b0410440df81be025430d809902d21974a4640df81b2064c006814300a20b4404a80dd0016065c0ca861f0c3602640b480df0cf611eca4682710a6a14cc15b81c70582146206fc0d9032600340a18015012a0374005862100ae02640018a9912f6020e0418004801b025406e800b0c42015c04c816929de04fc0068567037e06f451e8b272cc5003600185110019036604a80d901bb187c4d640d98016007c04a81970c42015c0b380032be600140418727018f0bd449e840f067a155466540838c5e007c36e816714721dc43c1893311da094467e4057812a02640b4864d0872037406f87ff0c6e03642bd85eb29de015c097947b225e1dc414d843f1326133c3118197135a031c00f87330ac24fe4491943880af02640b4809501ba0364a7785eb0af618dc06484390c9a020c23a85692a22168402b879b0d1e264cb5c952a810702640b4809501ba0364a7785eb0af603243ff86370006037c21c864d02ce007cb4992d50dba03a4a50829b099e1ee438e86232496065cb5c9263275a0ca40638733127a39c4041833c818f059c06340e99b1a3564001843928f2014cb5c80e914720bec4bd40e98af618dc21c87bb0f92264c2b795c10d6e5adc15b40d9812a032406e87ff0c6e000c0028145074603a400f85610dba03642b384c90e4e143c2d98f5c81b3007c2b0800507460b9c06c40e9887217c423a8569016e052c9d880d9018a156c74240df817e1ffc01140dd809a059c0648acb070e31e2064c1cd0129031e63f83d119a5025605f8099009a059c01f897310021e7c005842108ea2e9c39e80b903e60e1404e80c70c0e17d404a857f0642268c9cc40c782ce558205cc79f08422e9c39f873d0016000c54c89e312f613540fe81d7079a1024516404d809a02640b381d703aa536c30080b900161084063888d01ba0ce405840c7809a0754063851b013202e4210957d03ae1ed4975885306062232063c0990a3601340ea80b903ae1e7c0b394db0c020fac8f7841f04060f62061c0030e3102e6400804da9b60132025c78d08d21b742f288d325fa4a6c47387a90095013628d81670ffe30b43a3804d0a9e039404fc0f52b1101363ff81670132013404f8a19003d027e28d8747185a15ac2a780e520621a4c2b587471e425cfc0de96e10be237ec52386c10c8e1c9c4e480b9018603440598df113ba1e6c04f40c38d8236941508245026102e642281ef03ea1c34014404d8ffe059c67e80b9009a255205cc16719fa146c3a38735013202e40f78ccb081e1ce44a6882f10f6249406181cd0249030e001838f013a07d44cd40b98c6e000c323864f0132059c0118c7707a2332c3dd841b039a065c9028459024a03cc13f81211b1a35d204cc0c3039e032404c80c30172037c00f85f3000a0dcc2ee85790f22031c322815708260df456c809d249a194c04a884d109e230c46a882f124a119c0b387ff0c6e000c63f90b103ea15ac64f80e30972340c53f964c818f17cc00283730bba1e440b38ba10ffe031c465888b06fa252c4a6809d11ce20bc43d8925012a000c0fa866113360e7423a90d110f2108ca7b86e70dca1e9ca60877113f1039e211809c81bf02e404c80c90186039c06f87ff018d039e06180b90ffe10aa06fc93d0dba00142ee879101be1ffc46540df8ac218bc2bc8645030e055c070924d105a14fcabd884b109a068494840c981be02e404c8167245e032206fc0c3039d03660b383f7024903261b98204818f105420988ca818702641bf80b902ce030c0e687ff15a1030e05c809901860734445894d124a20bc46a87df0c6e059c4b280c701922b2c05b81250296156c62c40c9af1e327c09240c782ce15ac2b4812503622b2a061c01f0186105449e40c380160dfc0b381cd15a102e60ea80350192075440080bf02ce026405c8b4f07d6031c212815d00160f64b72959e81730754400800b01320df404e80950132075405f88010016032406c840706fa027405c80c302ce25cc1c980e7031a057406f80e90f6a15043b8810303e65b2c17181ed038a0b2a081c16711e2567c682811d279d03a60b380e881bf059c43b90e101be0f440d081a30f6a150463e877111e2315c68240df90ea247c43e881710ee43848f380bd031a120c0b3825d0f6a18f439385412caa001c3b8803f077e1cd429185210b5217dc25e858b0a2e113468240b982ce07544b98801001603241c980e7013202e406f40e78bea14f44878bed08ea1cf407390cd09660254431918114f60eda073cbed0e7a17d40ae8451089e0d944c5977a8173101c0c6800b01b202fc0b38973105220ac43a88410172027400180e701d30f4463e819103ea00fc014825914b9039e0b381ab034a18bc08e88591a09037e0ea88010016032408280d982ce036c07290cb046903260ea8801001602fc04c81670c02032449089291082) (q (ReplayFast.packedGroup 6 0x236c29e82650bf6163421f812e8103025405a807b010206c205ac081009e06cc05f8b4506f2020c2d885e30f1a0e041f181a9191a189c08f40818366193c0028b4506f2020c0b0879f03d21ed4646909911fa24948f5842125d61cac2b195eb0eb2086404e87130452568c1ee92f5023a044c0e884dd016a020426a82b70c562b5a0d9c1b3191a47ac05f8b45070248bc1f141b3a3d602fc5a2909911ee45840d99711009d06ce8f580bf168a0e2c10c81ad013902d605a892e83631a1402741af970a58e42ea41ab8bde04ecad141a98bde0d2a0d2c0051689068e359813e834302dc2ea419f84ca14e20cec0c50242168a0ccc01f297e04ba0cac2650a69064e1d883e88063079401841918b96428a0c7c311042d007600e834e806f065c01b418d8d5e11720c3c193189902a62ec80a8830b052c25a417f8d0e2722013c027117105e60018c2082eb052c1f7415187720542012c003004905c6001866a82db000c2614167829636a20b2c00312f5058e00183d882b3000c2a0415780061c720a5c0030e4d050e00187228137120c04d4141890615ca09fc48308c504de241845e803f12e400f41318962007a097c4b3003d04b62b2801e8257128c00f4123894a007a090c44d003d046e228801e822b127400f41038932007a074c497003d039e24a801e8127024c00f40e38dca007a070c453003d037e373801e81bb12b400f40d98956007a064c4af003d031e250801e8117022c00f40918122007a062c5ed003d02de23c801e815f11dc00f40a788721a3a04ccca702ce2cea04acabb02ce29a2041c7b3192d01ee50f8bba80e72b2c0b38a7080d732a40b38b3c80af10bc568404f9142334a026c43713f5008e3418872801b192c57b400ba84a49e2002c00500160752002c04f0ffe002c026800500f60e72002c06b001a008c3ff800b02ce50fc0c6803b00e648bc02b80050b9e15e431791270106232c56c8cfc8107190c3d78be1129225344628925097a14cc29e91ba80e700341e887ff0016059c63f85591741015e04c81610c8e01cc2f985d508fa496400f800d0726002c3ff84292bf2523401d802307a6059ca1f818d04120dac02b893d0ac2232c0708aa52af602f41cf407380d61ffc0068393001610a40b3943f0b8a185c6f794a5185901ae04c8161001a0e4c00587ff0852059ca1f87471c6e00ec03585c71bd60dac3618865047a0904031874280d71ffc3a3803b001a008c1e883d30132002c0b3943f040a455c31b874702c217cca468e370e861a1c0208393085201ac23282dd203d01ae32386370e8e05842f9948d0e8643a437c8c1903ea01ccba18328804717cc04c81610ffe00341c9800b0852059ca1f8647053e18dc035803b291a0da401183131c6e1d0c432955b21d2163cacf811123b1008e3ff800d0016059ca1f83930852000c3278023013205841789751053e17cc035948d12f6001c3a7853e80d700cc3a3831280771b7c073400d8ffe059c006806b010600ec669800b039e000c04c82ed11d61eec0b38a3f15320584a6b8709245e07fc612887107e200ac56c8cfd0e4e1504476817906825272041c04d001a01ee2ac833080d700340c3804d02ce00ec6818c7f19a601ac683800302ce1b8c3968cfd017a28d2035c00b0132000c3dd8511226217ac2bd804d02ce340c63f84390c6e191c1c38ad12d060564260804112f61a3c14e84cf10c21c44015872b00d633f40ef80c50ab60ad49b982dd1066108c495875a80d711f42f584390c6e159c4de80e300d6440428789350742568a01dc559001b193c00581671776232c03d802302ce002c5d0804d073a1eec4d780030132003454085f3010615a43c68095226200ec0ef851102b225549c7897b053a0b7415b8da525a10256520826d0c5e1ddc1c280e70909020e399801f0f1a50e42f286dd1246239c0d4407b8016232c0e780990f1a000c17688eb1532002c026839d02ce26bc31b81610be6535c0ff8709245e3094438802b07e22904246926f127a18bc2ee861b1292007ca4690e1293a01041a0883e80af1cdc17791b4809f002c0e7400d91ba002e026809900ae003403d804d02ce003404a800b0ffe340a005c04d02ce00340648acb031a002c67b8057012a190c20787af0e665df44a4884109b633fcbb295f280170034026804f003e002c1988083114a096a041c05703de0262027c04d001a059c0278cff012a18d402b80990ad6073456580a70662020c4a490e1290210fc057825b08360bb419740afa1c2520421f88410c8618bc2bc818d0f5e4bec46280bd0aa1029e3ff809481070cc45f0807b83de096a027c04d001a025402b80990f0e1dfc12d87ff0f0a0cc48d6840f014d003602b8095013200343c28a99000605a4a77804f16f625ea027c7852be604fc09b857b0bd6011c0b494ef12322afc5bd8a2d0cc24e42023c211001501162e2955e801b02543ff8095001a015c04c80450bce02da022c567003e158436e807b000607bc39381f511da300c0958673019a09c2006c099012a015c0e680050c5e059c006804503de011c063801e808f07bc00181690be215a4a7a95952a121b5c21f8017002a014c027814b038a138c16e915117be0dac3b8878b0e4101160b4879f06da002c2f8847529ea565410893f70d5215fc4cf92ea801b0114447800d00ae) (ReplayFast.packedGroup 6 0x52c0c1859f026a19840ea933b0056050400e8800804702840138801285e075c062812125ae1f1c014863d033a55142bd814b000610e40d6813501020a6c01184cb0fe2145c02e8a30810302bc071805a804f009c11480518142075a013c005014200a40a5808100a2070435a95450f8e0344325878919161d94169814902222b0c15a8239004e0c32068c0a11001020605081c10052052c0018081019e07dc16e82b4810310e49c180290d6a0284400898b0f8e04b429e95150102091400282d3070200145ad8b5916ae189c8238c1d1a862bac049c15d03050206002801b08fe0b4a00dc145025a070c3b486610c7a052c001801b0b7616f42e08801018a031c3c4910d01a20b1c04085170c3e15bc0d381c68103070c0a2801b018a443406885bd0b761f1c0a88ac28037070c3e38145025a1984001811901a2006c27b8081078e50bc561968f12fe4a643b483b110021e240d387fc803706e400181c30ed2046406882c7028a18f40a582b90a2e132c00d811703a2502c1af82dd0126094c07184568037052c31e81b90a2e184430b81190cc203440e18145025a000c00d85cf100254cc30f86110c2e0ec4b3a90ee80371da416385d525320bfca05880100361fc40798b8903a9074621c8117128e502a0dcc1c3028a1da409081b8823305140e1863d029604640e88517024244320e8c1190396070c35a81450ed2198431e843909e6132c266868f015e20048868087275a168c4a396e4839718f40a58617059a145a08cc1c30f8e0514330800309ee02041e3910c8103033c06684390c36185408c940b14624a6404041458386198431e814b0872051430f81192246502c0cd83b90766034450495151362084c16c414583861f1c0a284f3078e070c359928a828b072c0e186610c7a05142d196e5093e07720a2c1cb03861da4330863d0296077c0a284dd2dca16b40e883012532145c06886170c2213241d896750665077e00282d3038619849c18491221a1b7422b81df171e05020efcd7107220c9c6c341dd800a09bc16941cb800a070c3b481cb0f12076e16985ef04dd072e0e186610f8e17042de85bb0ed2000c33886730d6a034416381cb02320ee489141cb8c7a2e3c400856f0e8a071e1d88ba6838719840e0c0b1100106e63598788836b4eb49c582b6836706b40fa8b11036e0ae41098a30817736f405d8dc481fb0284206826500f6300caac801e8123024407e417b8ba205ec00f4061835a01820d2cdbd205a4d5c3c741a19682007a0cfc46b000d04062068265033103fe09094a081fb022c01540ad8c1618741ad405d82be0682021c53d0ac2067c00280fd02020b7436081b904460a441508043015a218c12080ff034a0c647798ee900ba0c6c3fc838d0c7d06963a78efb057e3bc207fc1b51c3d010e07e81010d820a440dc82dd01fe010c0d281b30e9e1d441628ffc836739cc3a98e70834b09045e08e47057a38fa080c0fd020203fc0218e530e9e3944a3882c51c81040629e8561033e03f42ad80ad1e120ed43a78f0728e21a9477a82bf1f722e7c4028ee3044609d452481a51e0102b607e80ad0e9e1d4478281b91e4502b607e8f250ea63c240dc8f26808703f429e8561033e156c0808043015a0be481b9471034a40ac0d993191f0e165c1198a48836740ac1118003055a29247c341a58a1607c2056c2dd0d8208fc0dc8291015a1d4c7e982bd1ffd02b67ea82bd2001010e43185610ab6069402181b3015a2dfc06c902b052e3e1c5248223289a08947e141b39fca0ac45cf81b2834b0364a3881b920563f940d282ad1f0e2924111944d03670af47e141a586aa2c3c594410181fa14f43a78751020251c40d281b90366090ca3f41b98d820aa20d9d47103650696a3882dd034a06ce1628fe0834b51c4a26947e8203040416e82f9289a25b2080c10105f2090c4b641018d8208fc12582911fa20af47fe40fd8ac2156c08081b3034a03f40dc874f0ea2070476b88631d6907060e082dd1d661a9440289c68383088c0e18eb301b2092475781c11d11070e360823f0526092c74c82bd1d4506e607e8eb705ba1b0411f824b1d363b643a982bd1db60a4c75341a58a7a001408081b30ab6069473f8f0905ba1b04122822304963ba479287530d2e3c9c13b829314c9069608081b30e9e1d440d28f2310c63c1a0d2c7510a7a158408081b30ab606e416e8f050d4a2014775800301b23c040e18ee3034a0afc77a41c3844a29220dcc22303723c1406c82491e023b8c0e0c003149106e6360823f0526092c53282bf1ddd040629e810101fe215c5de82dd0d821d3c3a88e7d1cf60a4c1208bb5057e39d20d9c1b90e9e1d440e080fd18ca383c70682dd0d820a4c12081b3057a38120e0c7510e9e385c70e8e1b05ba1b04149824103660afc70941b99c2203f470f41b58e9e38720d9ce0701fa38520d8c0af003d06960018298832b00145ad411f800a2d52089c00505a502fead2804e816b00141594095800a269a041c005119100260988009003d02064a381a080f713240ca404f800a2d141c68081169e01ec3ff804e80f702540408b4f016a020c32981cd00f502d60d280b500f6025404081cd169d02d604a80b507160274bdc81ac816b02540408b4f08021e342f995a3023a5e9412d803b07020f8c0d48c8d0bba56a490e97b910a2)))) (q (q (ReplayFast.packedGroup 6 0xb34a1787bb010a00ac0af81f50d6e0314052807104c6054403d805d016e262c5a080d1003d05460f080550d6e0244065d22f027d029604e94d703c201540158501014a057c35b8055018a50bc166807b016e0682038c1f5013a00640f0805529ae0b34a1787bb010a00ac0af86b7018a0ad427f80a5190601ec03881a0814b024406585610dc240b2042c19b019a098427c82b48033029400c87bb03ea50bc02a86b7059a078403d805103ae18d40119237039e065c4f08beb0c4613ec64180f300e258f400f407b813a00de04286e100d2393a00cc1f505ba07d432c812300aa025c032807b003207840e7803700661d1c0219030816b02d404e4117822e013c811803304ca4a243d890b0800b0014b074149800a18fa0a3c0050619051600282aa826b00144714131800a20ea08cc00508d9045e00285b082230014a5c410f800a261a07fc00507c103de0028b568157001459b40a7800a2dda046c00514d502260028b5c80ef00145bc406d800a262201cc005130900c60028aea805f01b40774027886200aa011c40d0bd604fa006c0050b6203d441d84291e2d002e002800d0296000c21c82d30016008c17c9729006200bc0138029057201dc87d86f9019a01ec3ff818b2ab203bc554822e806300140a5803902c602c4630804f10021ddc1e480ff16b100be0a5800d0016008c17c86cd2e5218f42488121033a1664098402782960034005802305f200e431e80030872009435a80270c9e158c89f901d005e1da4429900524ba0e541fe804e805f10e40a5800d0016008c17c80252e5218f4347802f0f11009631e8025016238dc0204027801a002c01197290c7a052c21c8027053600be09092dc804f00140a5800d0016008c17c803905a618f40019383221a1d143a1925d0ffe1fd414b8b5b03c60f240274023800a002c169800d029610e416e801d02e2059c26680ad0d66008c02a8239004e1e24886876514260c32013c171024205d436e856104be0c747ae4023800a052c006801d02ce02b40b8800b05a6008c248812102ea1b742b08fa904be0c9c7ae4023800a052c006801d02ce02b4265863d24ba1d140b886b3164200a426682d3014e1ffc01881d480170014169800d0c7a052c21c802f00160074123817102ce2b6c01486a90c2e184426584cd015a09c401180e30242046c5908a0d07ce1d940a383e48047158425d808c8017001401782d3001a052c013800b01c61b0c2b086db033d002e00282d3005e002c013847f000607e4006814b0b0e10e40c28023278a19dc1864027805e000c00581f9001a10e4013856101c60614011910c804f001400582d3001a10e410b826f061a0c7c819910d0406008a005c005029600bc001858705a6003431e82b9001603342b084171b7a063c6df82171f021a9c3b481d1064e38d43c493570b323cf2005c0050006033431e814b082e1a9c645802f0b0e0b4c006843901c650bc01193830f120edc590876500160f940a383e6801700142878b7d0992002c18695a5014d008e31e814b053603dc96e401d800602aa00dc0050ac618fc8938b5a801b00140138005001a0b4c011801d0036000c08782910222045c4008089025a04641c0873516ad046600283c12e0a43ec10e830c822f1ffc2b380a68223001400682d300360f9a087c023001a006c31e814b00060ae42c384f7000a50bc3e382d307ce5b34311830b2d72198424f830c814f00cc3a383c0811318f40a581410976473a006c005004600340a5801d00060a5c31e810f0a2e132430f8611267607dc35a82d3003609bc21c80890056534409a84910f1212043b287c4801b052c00e8003052e18f408785170996132430f8611267607dc0e580230d6a10e49738111014208a404080a710021d9402e80f303aa00345074111803a000c14b810f029618f428b84c90cc20502087c005000607dc00e82970396008c35a82d3087213cc0878111027e1654330811703ae000c0fb82970396022431e81d50c9a06ec9dc4117800a075cad1830c82230284063812101ce075c0ea864d02ba0cb42ea410f89e6000c00e82970396008c31e84bb22b6028406380e7021e04443f58800818b08a42f7813e8047001405881c10142159c06282d2803b0014011801d01620b4c40080b10ace03161c0800516ba27bc5ab401d803a00be0028027813a0e14169401d8cc200a401186b5003a000c0fb813f005e009c0eb402f8c7a052c08b402780521ad400e84910f121d946458027005e0014001802903ee10e431e899313be0b4c00e80230036052ca178e3502822b0c281830b18e1009e0a5863d0052008c00e80270d6a000c0fb813f087212444c9865d018a0a8408bc51709920502062c005003a19742e185c10b7a16ec00d814b056a2b0c169830b10020014186836718e1009e35a84911c69007600281db000a008c014814b003a058c05892d70a02243415a82471002159c3a382d30dba00cc184401d800a052c31e81b50af6008c014800308721ad4a8a81dd05a6007406685010b4604ec0af80c5004e38d4a179356818b001421c813b029618f40da82d300525454109830c804f001401481dd000610e4011814b0c7a06d4a8a82d3003a033401785010b4604ec0448254803b00a40a582b5048a001401486b5029618f40da801d02c20c3200ec77b0c7a) (q (ReplayFast.packedGroup 6 0x141406780cd028208a4030802b03822ea48b2954700421194950807710021ed43fe89df26ae20dc333406184520754b75808b022a0244033893f0376160409987f7030d014600382dc806f001c16e800700a2196404e803703ad017e07a8131012a10ac01987471e35001e001800b03ea000400e8155060e088c2838505019a021c26b8417004201842b380a10ffe1b743a3803300be001c7c340618002000c0058507019a07d4282801d082e00843be8155060e179c111808709ae200403081410dba267c02f80071f0e3e0c1138f850dea38d434d80c30cf6245c02e8668800f1a8c0ec885b10be226c40a8083000e40d41ef8e350cf60bf2041c7190de61bd402e83df06a9017e8148f7f2056586434e805e80c3002c00181f50002007428380cd0a0a105c3e380210efa0554a1783070bce088c067808709ae018406480e301ba03440eb816f1622277c0d98221010601640ea80f10ff2292472540f19af603c47be40618002000c005801d00c2075a043c0030035013e043804e81d30e4c08b400d87260032073c39303f50386093804e81ab09fc027407d80fa013a068c29d009d032e1c9965a818f116402740c587f2013a041c393010502f61c98a54816f0fec02740b5a95a013a059c3af009d02a60f7804e814b47bc02740a3a40a013a04bc7bb009d024e0cb804e80bb0e4c138403d852a013a015c00b0dbe000c000803703ae141c14080cf019a006cb28822900b602dc0db802a806f088c01b80a08003000c000801b0e4a2c540ac800100431e0c00540018cc2200433080010042075c0ea800300360504114815d0c9a179c0a5800b0c7a05b444a851715ae185c26587f30baa02bc4f14021800219840ea80210fea1fbc0df95c48043075c0ea800300362b5c0a58894800319840ea8837037a000429587b50ffa171c5c740018cc220dc0eb81d502ba1934001801b028200043e08459083a03cc010826327bd000633081d7028208a4b9f883703aa057432680030036000494c80d50042052c02e402184525cfc079803d016e0532000c66103ae05040ea81bd106e05743268003003600040a58b150ffa111c2e3817e8003020c02782290006006c3f687f110a650cc01e8021060a017427a829f00020e6c6e8405d80420044001801b056a0adca2d82dd048a07d4b89403d845203cc02a80b700ba016c3048617007a145a047c24904960ae2043c1931425005e00b843a80ff1034097407380e6144a03bc6c50dd501ce00b82b880cf019c0ae809680df0494039805701ca100ca5b40538e6a03da00dc661011e005c05280c5013a075c03b801b0256039c09180c70a7a50a447b916103aa057421f971106f201fc9d981c5056e07940598093023a014c054825300de1fa409d8581062a521c053407f86f207540ae81830c9a10fc08e80530152235c043807f0629021e0ae816b127e0e042108113245e029a03bc01b03aa057409580e70246031c4ce80a311be568c0298253041a084c05a857121da01dc06d893f06b20d140434077933a057429e8077056e02f49d980d3020a24fc869882907e21cacab2407782ba09640658077290e10842c087e8816b04b405a9265007e09645db80e500ee032e3c68a8a81470de400d4087887a044a00dc0e70246031c00d819503aa0574326843f0306047402980a9178a01fe2bd859f027a01fc089401b832a043c09580e70246031c21f95a302c20474029825303aa02a4109864d178a06ac0dd857b01c2048404385d50ae21e6c00d90d2805f2784017407f860e028c03f40c58f9e023c0638123018a032c0ea864901ce005c2bd81d702ba23c42ea8113253210f43b5909123c1032e0ea84ff03ae05740c640878b36167404340c589fe15c205ac4ff0a020ada052d18b002e023c091812b07fd023e047866103aa14f421f81c10dba1dc499888fb124650043ad81950e661cac1bc80770f8e4bac46f408f8cc20f5a043c07f069a044a03dc3d7028203b4a8940718d66068c4fb878500150196399808880ab0194079401780aa002c00b40558032005a00dd0e90d961a3a00cc01903ea02d200cc0550036006435b80c503ea50bc166807102ba06bc94c808e80e3075400cc6b700aa032c0fa809d003618f435b8055018a0064a1782cd03c2048c08180d9039a05ec0c0817d00f601c4145871f0d1e2dac38382a105f101ee3d080870d9604642138727224e41dc1c5814880e350bc0f08071068e1dac38f868f0996188c28a80cd2b2d01c60fa809d285e07843b2871f0d1e132c36f851505420e2c0d280fd0291006e31e86b700aa03140fa8071003601ec05280a10362007c05b81f5013a087c0f081b7148628c401582a3226d029604e86b700aa04fc0d4808480f701a402a942f059a07840508b4102be277c0ad802b099a059a00dc1f500e2027431e86b700aa031400c942f059a078403d82ad052e0a8428081cd014a034400d81771681006e35b804f013a029402a80c503c2568c8b289cd033e006c7ef83972f6a1fbc21340d18c4206c400f82f9130609940c8401b8a9e027435b81e101d245944e6801b224e0dd403540a58ac205ca03dc1f5013a1adc02a80c500f6568c042c38b028901ee30e80710d6e015409e813f0142059a038c6b700aa03140fa81c12a8a514200cc1f505ba00640f0805529ae) (ReplayFast.packedGroup 6 0x39ac008400d800210b400a8179000a1ffc917800f005e156c0e68c7305de003433a867d1532017c01e803b1c6a2a92006c005002a1ffc000842d02f2000c0e682ef18e62f7c08e922f001e18dc017855b004e050c71b80b7015a1984b79800d021614cc543803f08ce399a013c7ff02f2073417781f50bb62dec91786370be6191c021804101021b7455282410d8a555405e8097016e0314024815f004e4d5a00ac42d00020014917800f005e156c3b887ff002606b401e81cd00661d1c098809e80270004917802f12660046bdc80a6801f00143ff8001000a07340018005000210b4017855b18e61c140fb802d00260054008800f044617cc1838c1903fe04e40b082ef01ce14fc1ef8899224a07ac7d1403f8e66029a01ec2e900e100860198747026248c2000c03d071a008436b80050dba00dc000403d8ffe001201bc40d05d200f2010c38d000a1ffc02b802908064872002c42d03ae075401b8563000600142eb82290bde195c36e805511f20a24870872b06f20e0408981f5051e00fa002c02103ae075401b85630006178ca1488f9120623f48708833124a0de41c08113000a1b5c629875b0e26013403c9261011d0136395815d183207d4478806710022edc01f812f04ca1cd4035403f80d218b418a400583ae07540ae83810226306400181f506f200dc2b1942911fa249447d88ab004200fc026804f003e23c436e8077100237dc83f94870009013e2b19429120620cc47d88ab0bc601e40d6810702121b742f0849301b620042728d5500d10136233804d00f220440d6404d84a601d4369828f044100fe60c872b238606b400f827d11e209940d380428043075c0ea815d006e158c001807d00fe006c1328229035a016c36b942911fa24941bc875b0e56434c01f82410306013c591804d02ba04cc60c8a2d00420442027c0030036075c03f822900fa09940d6805b007e090427381d4807f01fc03e826503aa000c00d81d7045206b402d86d7006e158c0ae942911fa24943ad872b21a6178c62987130e0a07d460c807b057100de094803703aa05a4027899d00520fd44008bb700a20b6c80e800307920b7408980b903ea2f0c298803f01ae2a9c0728f1680a301f403f80830642075c1148046809f07541bc838911bd00f61328008806f0de446f81d501521c12017c379071a00f402c8037005e1ffc027402f839a018401497a5005e101401d921c807b01a41c68029006e01bc0f4803d00ba23f44928051014a02fc089872b223a0e148e1811d086a0272028c64f005207a402e88fd124a240c41988f710ea444402880030702044c1fa90970716018404e80b903ea266c017406f809e193c014849f2ce60172000c00100dd020e000937c80ff00041eb407d800215c203dc00101a501de000813680130004004407380020662038c001020101a6000809880cf0004a5f400580020012031c00101a90186000895480bb00042a640598002220202ac0012db501460008990809f000485840498002102a021c001223100f600089b6806f0004092402f80020c3a015c001023d00a6000855b005204941c6811e805300042b0855b0ac622040f8853d00021034132811f07160de404e8099035a568c1c0816100fe007c876811318325e1ca5f40278c32186c01e40258bc64eec47b91112ddd008e0e6809480432e2c33385ff299a28440e9401d86fe023200cc02701dd005e5f7800b811a0dfc05540078452075a000c0010006002c2f3863d0296006400e80170a2a05c45b5925d056e132c26680ad087e1acc4f187710efa001c36b85490d8a0b7402e80e30ac201c425d9331002601f41a18923122650e43fe8032800f052c000863d0032007428a80ad099a49740b880070ac201c436e800f00923b3c73480fb01e63c72003c14b000218f400c801d0a2a02b42f3800b0996278c05781710236133430b802110021e7400381d48043002c0a580010c7a006400e8515015a179c26589e3015e05c408d86b3099a49743ff802303621d1c16e803300aa06b40218f21026a4bbc5f74019800600040a58073019a002c06083070bce00ac010867b0d8a1b0c364819f0032009417e83df11324494014822301c6158481796191f0100a600c800b0002000c2f3814b018201cc066802b00421b143648025005219ec17e8671013a013c042402583ea3e4c04e8a13010900660018001029601cc066863d0016105c1ad801901f1008601580030002052c03980cd0c7a179c01084170d560612010c14b0002000c01280bb0056002ca1783070c7a179c3be802108ca278c71a8993044607d4265817f021a1c4428780d101b200bc400837b03aa075c7c08e4d176e05bc3fc8059172900be00084d70ffe03a40df9434804b00ac2f3800b0006009423289e303ea018a015c14b0c7a179c005800300020be4015802513c6132c03180190a1d00ae0a5800105f2000c03980cd00160304a1785e70d961b3401587ff0e8e5ca4880840d005e06c48e685d48057052c00082f9006e5ca401540378e7e2002015c6cd0d96000c000814b00e6033400580c10bce0dec0ea8dbd000f075c1148a10800319844008037025a002c33080010a0e01441408003000e027406780b100d21df4010802b133e075403d809a806f002ca1786610002000c003809d00a2141c140803709ee))) (q (ReplayFast.packedGroup 5 0x1d5436b837f001e0232009c005032a155c31480130e56195447e89252586043c055800d0112004c39e873f003a006400a801109aa07f200ec9e306e6044a00cc00d01121fd4009c01f002a14ec30e8011001a022430f9149008a02ac3f9801d003e004400680890c9605742ea80130451005600f8195002a0026395852b03ae0b5411480050aae18a432a88fd001224948f44015803e0654055801500fe14cc00286290f2252a448d87130ee202b200ac00d0112004400f87b500420654055810f0032000c00a40218ba607243fe401586fa02740eb8015001d00660088019045200d200cc0050156065400680890022007c3da85e30aae18a432a88fb11ce0df404e8791000603b4075810f00321e643ce81650fe6075c0d6800f0dae037c3d3898b077a1dc4a5e81830226062409987e88033001405581950bc6155c314865506fa027447c90e1003e0034044864b021e175400c857b019607dc5e28373107e044a00fc00508ce065490b88f7119e008407b805308e1004600d80110156007c07b80218026099200fc1950062009400240118022006e00687ff01110046008819501560034044810f06fa02740018013002a074c007c229035a003a00ac0050aae18a432a88fb11ce000c3c885e30dae037c07187a7028e1dc408980b500821a3c068816502a644fc0594013800a06542ab86290caa23e4870800301560df404e837f011a051c089922f03ea18b45e24011832a00c44cc80aa801b0014006801126e20652006c005002206542ab86290fbe0194006808d012e4e8c0189217265a23f413c8925093e03840518759178a044c06d8e2309ca1ddc62540118fbe00340468023000a156c006808d0f1a487438a803b01ed003e00f801b00b500360b781d7000a1f7c3238029001a30b407b84bf001e119c2e2910911aa253400186370bd21e34a5992cf260a025c2fe83f105d6031c0a78063012600c2007c0050bd2003407b84bf0fbe30b4014810f00da00e4330865f0006012c00486d7001e17e43d687ab0f5e004438981570f9e1d5494d9227211224842378357118e03fc27488990d3e241a008c7a90dae1e3451c87710f4e46ac49c400f800a1b5c3c685e9153623344988713071e1e9c04e877101c6037c224400d8fbe0194014816f039e1e34006891f22c21f844458be10f5202ac07081dc801b00148dd95670dae00da002c02b00031c1400287ff001a000c21681f5000248bc002800f0c6e00440e68257049a1b24010803d1c6a19cc0a1878305fa02da008c001085a06b400180130ee205f45ef400d80020014917802f085a000c00a8bdf0ffe04740068079035a) (q (ReplayFast.packedGroup 3 0x1c2a98003001a02243da81e90ffe2f140ca81d5247e4bac47e872b06dd001e00d80070036065400680890f6a000c3cf864b0016108497581690e56003c07b804704ca0024190400f800a485c47b88cf0aae13b488480db08ce0c842ea400b80360752001c017000607340084003800a007c0ca85570c5202ac00185e30f22195447d88e706fa027400580130ee21e9c48d86d7001d004e002800b0156065400f801506fa027400680890f6a000c009835b0c762f141b9811303122f7c08e92d9045206b403e8072802b00143898003002603dc25f801f032a155c31480ab0caa23dc47e88cf124a0df404e80530a8a) (ReplayFast.packedGroup 0 0x2003404480030ffe0652001ca53000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40866 : (runProg 6 (evenMask 217) (s40866,get4 s40866 0) p40866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h23 h28 h56 h60 h64 h72 h78 h80 h87 h96 h120 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u56 (R u23 (R u8 Z1211 8) 23) 56)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s40866 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R (R (R Z3315 u96 96) u120 120) u124 124) 128),Z7627,(R u1 Z3 1)⟩,⟨Z927,Z4484,Z927,Z927⟩,⟨(R u23 Z1580 23),(R Z5363 u96 96),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2310 45),Z6690,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u8 Z158 8),Z3555,Z7819,(R u8 Z158 8)⟩,⟨Z1112,(R Z4927 u96 96),Z1112,Z1112⟩,⟨Z1833,Z5617,Z1833,Z1833⟩,⟨(R u113 Z2514 113),(R Z6905 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3763,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1304,(R (R Z5078 u78 78) u96 96),Z1304,Z1304⟩,⟨Z1982,(R Z5769 u96 96),Z1982,Z1982⟩,⟨(R u113 Z2712 113),(R Z7111 u24 24),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u80 Z609 80),(R Z4144 u78 78),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u60 (R u28 Z1426 28) 60),(R Z5198 u96 96),(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6308,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z2989 126),(R Z7428 u24 24),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3359,(R Z7663 u24 24),(R u65 Z28 65)⟩,⟨(R Z988 u87 87),Z4536,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1617,Z5437,Z1617,Z1617⟩,⟨(R u109 Z2327 109),Z6755,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z194,Z3615,Z194,Z194⟩,⟨Z1133,Z4980,Z1133,Z1133⟩,⟨Z1874,Z5658,Z1874,Z1874⟩,⟨(R u49 Z2531 49),Z6965,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z471,Z3827,Z471,Z471⟩,⟨(R u28 Z1321 28),(R Z5101 u78 78),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2020,Z5954,Z2020,Z2020⟩,⟨(R u126 Z2777 126),Z7160,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z688,(R Z4186 u78 78),Z688,Z688⟩,⟨Z1477,(R Z5237 u96 96),Z1477,Z1477⟩,⟨Z2202,Z6418,Z2202,Z2202⟩,⟨(R u107 Z3045 107),Z7459,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,Z7698,(R u1 Z45 1)⟩,⟨Z1022,(R Z4588 u96 96),Z1022,Z1022⟩,⟨Z1742,(R Z5464 u96 96),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6806 u24 24),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u8 Z258 8),Z3658,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u23 Z1162 23),Z5005,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u45 Z1898 45),Z5692,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2600,Z7007,Z2600,Z2600⟩⟩,⟨⟨(R Z506 u78 78),Z3868,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1353,(R Z5133 u78 78),Z1353,Z1353⟩,⟨(R u56 Z2052 56),Z6046,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2834 u120 120),(R Z7234 u24 24),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u80 Z755 80),Z4254,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1516,Z5261,Z1516,Z1516⟩,⟨(R u107 Z2229 107),(R Z6474 u24 24),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3147 109),(R Z7508 u24 24),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,Z7777,(R u1 Z100 1)⟩,⟨Z1076,(R Z4905 u78 78),Z1076,Z1076⟩,⟨Z1780,Z5590,Z1780,Z1780⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6851,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z3712,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨Z1254,(R Z5057 u78 78),Z1254,Z1254⟩,⟨Z1956,Z5726,Z1956,Z1956⟩,⟨(R u56 Z2647 56),Z7047,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u107 Z548 107),Z4078,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1401,(R Z5158 u78 78),Z1401,Z1401⟩,⟨(R u56 (R u8 Z2068 8) 56),Z6174,(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨(R u49 Z2902 49),Z7281,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4430 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1543 u62 62),Z5314,(R Z1543 u62 62),(R Z1543 u62 62)⟩,⟨(R u43 Z2247 43),Z6582,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3232 u64 64),(R Z7573 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3320,(R Z7639 u24 24),(R u1 Z9 1)⟩,⟨Z933,Z4510,Z933,Z933⟩,⟨Z1584,(R Z5374 u96 96),Z1584,Z1584⟩,⟨(R u109 Z2314 109),(R Z6719 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z175,Z3561,Z7840,Z175⟩,⟨(R Z1116 u24 24),Z4939,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1850,Z5627,Z1850,Z1850⟩,⟨(R u113 Z2518 113),(R Z6934 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3771,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u28 Z1308 28),(R Z5082 u78 78),(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨Z1986,(R Z5782 u96 96),Z1986,Z1986⟩,⟨(R u113 Z2719 113),(R Z7115 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4151 u78 78) u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u28 Z1430 28),Z5202,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨Z2175,Z6342,Z2175,Z2175⟩,⟨(R Z2996 u124 124),(R Z7432 u24 24),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3392,(R Z7669 u24 24),(R u65 Z32 65)⟩,⟨Z993,(R Z4555 u96 96),Z993,Z993⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z5444 u96 96),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u45 Z2331 45),(R Z6781 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3619,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1137,Z4985,Z1137,Z1137⟩,⟨Z1878,(R Z5665 u96 96),Z1878,Z1878⟩,⟨(R u113 Z2551 113),(R Z6971 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z478,Z3831,Z478,Z478⟩,⟨Z1325,(R Z5118 u78 78),Z1325,Z1325⟩,⟨Z2028,(R Z5982 u24 24),Z2028,Z2028⟩,⟨(R Z2783 u120 120),(R Z7190 u24 24),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z694 u16 16),Z4206,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1494,Z5241,Z1494,Z1494⟩,⟨(R u43 Z2212 43),Z6434,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3105,Z7474,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,Z7703,(R u65 Z65 65)⟩,⟨Z1031,Z4604,Z1031,Z1031⟩,⟨Z1755,(R Z5468 u96 96),Z1755,Z1755⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6820 u24 24),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z267,Z3675,Z267,Z267⟩,⟨(R u23 Z1166 23),(R Z5013 u96 96),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u109 Z1918 109),(R Z5708 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2605 113),Z7013,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3882,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1357 u92 92),(R Z5140 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u8 Z2056 8),Z6058,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R Z2838 u87 87) u120 120),Z7240,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z767,Z4324,Z767,Z767⟩,⟨Z1520,(R Z5269 u96 96),Z1520,Z1520⟩,⟨(R u107 Z2234 107),(R Z6482 u24 24),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 (R u126 Z3186 126) 128),Z7542,(R u128 (R u126 Z3186 126) 128),(R u128 (R u126 Z3186 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,Z7784,(R u65 Z117 65)⟩,⟨(R Z1089 u87 87),(R Z4910 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u43 Z1789 43),Z5597,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2496 49),Z6869,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u23 Z320 23),Z3721,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1278,(R Z5062 u78 78),Z1278,Z1278⟩,⟨Z1964,Z5738,Z1964,Z1964⟩,⟨(R (R Z2675 u120 120) u124 124),Z7079,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z557 107),Z4096,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1410 u92 92),(R Z5165 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2080,Z6190,Z2080,Z2080⟩,⟨(R u113 Z2928 113),Z7406,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z883,Z4444,Z883,Z883⟩,⟨(R u126 Z1552 126),Z5319,(R u126 Z1552 126),(R u126 Z1552 126)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6594,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3237,Z7586,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,(R Z7653 u24 24),(R u65 Z20 65)⟩,⟨Z960,(R Z4515 u96 96),Z960,Z960⟩,⟨Z1588,(R Z5381 u96 96),Z1588,Z1588⟩,⟨(R u109 Z2319 109),Z6728,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z182,Z3589,Z182,Z182⟩,⟨Z1124,Z4946,Z1124,Z1124⟩,⟨Z1862,Z5638,Z1862,Z1862⟩,⟨Z2522,Z6942,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z437 65),Z3810,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1312,(R Z5090 u78 78),Z1312,Z1312⟩,⟨Z1991,Z5818,Z1991,Z1991⟩,⟨Z2731,Z7139,Z2731,Z2731⟩⟩,⟨⟨(R u45 Z634 45),(R Z4158 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u28 Z1434 28),Z5211,(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨Z2179,(R Z6356 u24 24),Z2179,Z2179⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7439,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3397,(R Z7675 u24 24),(R u1 Z37 1)⟩,⟨(R u28 Z1003 28),(R Z4560 u96 96),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1678,Z5448,Z1678,Z1678⟩,⟨(R u45 Z2338 45),Z6789,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3637,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1143,Z4993,Z1143,Z1143⟩,⟨Z1884,Z5672,Z1884,Z1884⟩,⟨(R u113 Z2555 113),(R Z6976 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z485,Z3858,Z485,Z485⟩,⟨Z1339,(R Z5122 u78 78),Z1339,Z1339⟩,⟨Z2041,Z5998,Z2041,Z2041⟩,⟨(R u56 Z2795 56),Z7196,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z724,(R Z4216 u96 96),Z724,Z724⟩,⟨Z1503,Z5249,Z1503,Z1503⟩,⟨(R u43 Z2218 43),(R Z6458 u24 24),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u45 Z3124 45),Z7481,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,Z7724,(R u65 Z69 65)⟩,⟨Z1038,Z4648,Z1038,Z1038⟩,⟨Z1770,Z5480,Z1770,Z1770⟩,⟨(R Z2457 u16 16),(R Z6825 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3682,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R u23 Z1170 23) u24 24),(R Z5020 u96 96),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨(R u109 Z1931 109),(R Z5712 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2616 113),Z7023,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3886,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u28 Z1361 28),(R Z5147 u78 78),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨Z2060,Z6078,Z2060,Z2060⟩,⟨(R u56 Z2846 56),Z7259,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u78 78) 80),(R Z4332 u96 96),(R u80 (R (R Z825 u72 72) u78 78) 80),(R u80 (R (R Z825 u72 72) u78 78) 80)⟩,⟨Z1525,(R Z5276 u96 96),Z1525,Z1525⟩,⟨(R u107 Z2239 107),Z6502,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 (R u126 Z3196 126) 128),Z7557,(R u128 (R u126 Z3196 126) 128),(R u128 (R u126 Z3196 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3528,Z7791,(R u65 Z127 65)⟩,⟨(R Z1094 u87 87),(R Z4914 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u43 Z1804 43),Z5603,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2506 113),Z6875,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3737,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1284,(R Z5066 u78 78),Z1284,Z1284⟩,⟨Z1969,(R Z5755 u96 96),Z1969,Z1969⟩,⟨(R (R Z2680 u120 120) u124 124),Z7091,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u28 Z573 28),(R Z4124 u78 78),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u28 Z1416 28),(R Z5172 u78 78),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R (R Z2099 u72 72) u120 120),Z6214,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨Z2946,Z7414,Z2946,Z2946⟩⟩,⟨⟨Z907,Z4469,Z907,Z907⟩,⟨Z1572,(R Z5342 u96 96),Z1572,Z1572⟩,⟨(R u107 Z2273 107),Z6630,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u128 Z3242 128),Z7605,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,(R Z7657 u24 24),(R u65 Z24 65)⟩,⟨Z982,Z4529,Z982,Z982⟩,⟨(R u23 Z1592 23),Z5407,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2323 109),Z6742,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3601,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1128,Z4955,Z1128,Z1128⟩,⟨Z1867,Z5654,Z1867,Z1867⟩,⟨(R u49 Z2527 49),Z6954,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3816,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1317,(R Z5094 u78 78),Z1317,Z1317⟩,⟨Z1995,Z5838,Z1995,Z1995⟩,⟨(R Z2759 u62 62),Z7148,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4166 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1470,Z5216,Z1470,Z1470⟩,⟨Z2197,(R Z6402 u24 24),Z2197,Z2197⟩,⟨(R u107 Z3037 107),Z7453,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,(R Z7680 u24 24),(R u1 Z41 1)⟩,⟨Z1016,(R Z4568 u96 96),Z1016,Z1016⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5455,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2360 109),Z6800,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3652,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1147,Z5001,Z1147,Z1147⟩,⟨Z1888,Z5682,Z1888,Z1888⟩,⟨Z2575,(R Z6980 u24 24),Z2575,Z2575⟩⟩,⟨⟨Z499,Z3862,Z499,Z499⟩,⟨Z1343,(R Z5129 u78 78),Z1343,Z1343⟩,⟨Z2047,Z6007,Z2047,Z2047⟩,⟨(R u23 Z2805 23),(R Z7227 u24 24),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R Z749 u16 16),Z4230,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1509,Z5257,Z1509,Z1509⟩,⟨(R u43 Z2225 43),(R Z6466 u24 24),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7489 u24 24),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨Z88,Z3491,Z7771,Z88⟩,⟨Z1042,Z4676,Z1042,Z1042⟩,⟨Z1775,Z5498,Z1775,Z1775⟩,⟨(R u80 Z2476 80),Z6837,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3688,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),Z5035,(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨Z1949,Z5719,Z1949,Z1949⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7028,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u43 Z532 43),Z4070,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1397,(R (R Z5151 u78 78) u96 96),Z1397,Z1397⟩,⟨(R u8 Z2064 8),Z6118,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z7267,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4368,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1533,Z5292,Z1533,Z1533⟩,⟨(R u43 Z2243 43),Z6526,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 (R u126 Z3200 126) 128),(R Z7569 u24 24),(R u128 (R u126 Z3200 126) 128),(R u128 (R u126 Z3200 126) 128)⟩⟩⟩,⟨⟨⟨Z141,Z3539,Z7805,Z141⟩,⟨Z1102,Z4921,Z1102,Z1102⟩,⟨(R u107 Z1819 107),(R Z5610 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2510 113),(R Z6889 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3759,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1293,(R Z5073 u78 78),Z1293,Z1293⟩,⟨Z1975,(R Z5762 u96 96),Z1975,Z1975⟩,⟨(R u49 Z2687 49),Z7102,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z593,(R Z4138 u78 78),Z593,Z593⟩,⟨(R u60 (R u28 Z1420 28) 60),(R Z5186 u78 78),(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6298,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2971 u62 62),(R Z7423 u24 24),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z922,(R Z4473 u96 96),Z922,Z922⟩,⟨Z1576,Z5355,Z1576,Z1576⟩,⟨(R u45 Z2300 45),Z6658,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3252,Z7619,Z3252,Z3252⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3317,(R Z7634 u24 24),(R u1 Z4 1)⟩,⟨Z930,Z4488,Z930,Z930⟩,⟨(R u23 Z1581 23),Z5367,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2311 45),Z6694,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u8 Z159 8),Z3557,Z7834,(R u8 Z159 8)⟩,⟨Z1113,Z4931,Z1113,Z1113⟩,⟨Z1837,Z5620,Z1837,Z1837⟩,⟨(R u113 Z2515 113),Z6908,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3764,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1305,(R Z5079 u78 78),Z1305,Z1305⟩,⟨Z1983,(R Z5773 u96 96),Z1983,Z1983⟩,⟨(R u113 Z2713 113),(R Z7112 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4148 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u28 Z1427 28),Z5199,(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨Z2155,Z6314,Z2155,Z2155⟩,⟨(R u126 Z2990 126),(R Z7429 u24 24),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3372,(R Z7664 u24 24),(R u65 Z29 65)⟩,⟨Z989,Z4552,Z989,Z989⟩,⟨(R (R Z1619 u87 87) u96 96),Z5438,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u109 Z2328 109),Z6758,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3616,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1134,(R Z4981 u96 96),Z1134,Z1134⟩,⟨Z1875,Z5662,Z1875,Z1875⟩,⟨(R u49 Z2532 49),Z6966,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z472,Z3828,Z472,Z472⟩,⟨(R u28 Z1322 28),(R Z5115 u78 78),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2021,Z5956,Z2021,Z2021⟩,⟨(R u126 Z2778 126),Z7163,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z691,(R Z4188 u78 78),Z691,Z691⟩,⟨Z1489,Z5238,Z1489,Z1489⟩,⟨Z2203,Z6422,Z2203,Z2203⟩,⟨(R Z3047 u124 124),Z7462,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3454,Z7699,(R u65 Z62 65)⟩,⟨Z1025,Z4592,Z1025,Z1025⟩,⟨Z1745,(R Z5465 u96 96),Z1745,Z1745⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6810,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3661,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u23 Z1163 23),Z5006,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u45 Z1899 45),Z5693,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2602 113),Z7010,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3875,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1354 u92 92),(R Z5137 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u8 Z2053 8),Z6050,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7235 u24 24),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4274 u96 96),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1517,Z5262,Z1517,Z1517⟩,⟨(R u107 Z2230 107),(R Z6476 u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3150 109),(R Z7509 u24 24),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,Z7778,(R u1 Z101 1)⟩,⟨Z1077,(R Z4906 u78 78),Z1077,Z1077⟩,⟨Z1781,Z5591,Z1781,Z1781⟩,⟨(R u49 Z2490 49),Z6852,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3715,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1255,(R Z5058 u78 78),Z1255,Z1255⟩,⟨Z1959,Z5731,Z1959,Z1959⟩,⟨(R u60 Z2648 60),(R Z7070 u24 24),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u107 Z551 107),Z4080,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1407 u92 92),(R Z5159 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u56 (R u8 Z2069 8) 56),Z6178,(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,⟨(R u49 Z2911 49),Z7284,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4431 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1544 u62 62),Z5315,(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6586,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R Z3234 u64 64),(R Z7574 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3321,(R Z7640 u24 24),(R u1 Z12 1)⟩,⟨Z934,Z4512,Z934,Z934⟩,⟨Z1585,(R Z5375 u96 96),Z1585,Z1585⟩,⟨(R u109 Z2315 109),Z6725,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z176,Z3581,Z7846,Z176⟩,⟨(R Z1119 u24 24),Z4940,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1853,Z5631,Z1853,Z1853⟩,⟨(R u113 Z2519 113),Z6935,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z406,Z3773,Z406,Z406⟩,⟨(R u28 Z1309 28),(R Z5083 u78 78),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z1988,Z5789,Z1988,Z1988⟩,⟨(R u113 Z2720 113),(R Z7116 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4152 u78 78) u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u60 (R u28 Z1431 28) 60),Z5207,(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨Z2176,Z6344,Z2176,Z2176⟩,⟨Z2999,Z7435,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3393,(R Z7670 u24 24),(R u65 Z34 65)⟩,⟨(R u28 Z997 28),(R Z4556 u96 96),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R (R Z1623 u87 87) u96 96),Z5445,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u45 Z2333 45),Z6782,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3620,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1138,Z4990,Z1138,Z1138⟩,⟨Z1879,(R Z5666 u96 96),Z1879,Z1879⟩,⟨(R u113 Z2552 113),(R Z6973 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z480,Z3832,Z480,Z480⟩,⟨Z1326,(R Z5119 u78 78),Z1326,Z1326⟩,⟨Z2032,(R Z5984 u24 24),Z2032,Z2032⟩,⟨Z2787,Z7191,Z2787,Z2787⟩⟩,⟨⟨(R Z695 u16 16),Z4208,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1497,Z5246,Z1497,Z1497⟩,⟨(R u43 Z2213 43),Z6438,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3117 45),Z7475,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,Z7707,(R u65 Z66 65)⟩,⟨Z1034,Z4620,Z1034,Z1034⟩,⟨Z1756,(R Z5472 u96 96),Z1756,Z1756⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6822 u24 24),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z272,Z3677,Z272,Z272⟩,⟨(R u23 Z1167 23),(R Z5014 u96 96),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u109 Z1924 109),(R Z5709 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2612 113),Z7016,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3883,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1358,(R Z5141 u78 78),Z1358,Z1358⟩,⟨(R u56 Z2057 56),Z6066,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R Z2839 u87 87),Z7242,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z776,(R Z4329 u96 96),Z776,Z776⟩,⟨Z1521,(R Z5270 u96 96),Z1521,Z1521⟩,⟨(R u107 Z2235 107),(R Z6484 u24 24),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 (R u126 Z3188 126) 128),Z7543,(R u128 (R u126 Z3188 126) 128),(R u128 (R u126 Z3188 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3521,Z7785,(R u65 Z118 65)⟩,⟨(R Z1090 u87 87),(R (R Z4911 u78 78) u96 96),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u43 Z1792 43),(R Z5598 u96 96),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2499 49),Z6870,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z341,Z3722,Z341,Z341⟩,⟨Z1279,(R (R Z5063 u78 78) u96 96),Z1279,Z1279⟩,⟨Z1965,Z5742,Z1965,Z1965⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7083 u24 24),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z558 107),Z4104,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1411 u92 92),(R Z5166 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2086,Z6198,Z2086,Z2086⟩,⟨(R u113 Z2934 113),Z7409,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z904,Z4452,Z904,Z904⟩,⟨(R u126 Z1554 126),Z5322,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u107 Z2269 107),Z6610,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u128 Z3238 128),Z7599,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,(R Z7654 u24 24),(R u65 Z21 65)⟩,⟨Z970,(R Z4516 u96 96),Z970,Z970⟩,⟨(R u23 Z1589 23),Z5391,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2320 109),Z6734,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z183,Z3591,Z183,Z183⟩,⟨Z1125,Z4951,Z1125,Z1125⟩,⟨Z1863,Z5642,Z1863,Z1863⟩,⟨(R u49 Z2523 49),Z6944,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3811,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1313,(R Z5091 u78 78),Z1313,Z1313⟩,⟨Z1992,Z5823,Z1992,Z1992⟩,⟨Z2734,Z7141,Z2734,Z2734⟩⟩,⟨⟨(R u109 Z657 109),(R Z4160 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1466,(R Z5212 u96 96),Z1466,Z1466⟩,⟨Z2180,Z6366,Z2180,Z2180⟩,⟨(R u43 Z3011 43),Z7440,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3399,(R Z7676 u24 24),(R u1 Z38 1)⟩,⟨(R u28 Z1004 28),(R Z4562 u96 96),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5449,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2356 109),Z6793,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1144,Z4994,Z1144,Z1144⟩,⟨Z1885,Z5675,Z1885,Z1885⟩,⟨(R u113 Z2556 113),(R Z6977 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z488,Z3859,Z488,Z488⟩,⟨Z1340,(R Z5126 u78 78),Z1340,Z1340⟩,⟨Z2043,Z6002,Z2043,Z2043⟩,⟨(R u56 (R u23 Z2796 23) 56),Z7200,(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨(R Z746 u16 16),Z4218,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1504,Z5250,Z1504,Z1504⟩,⟨(R u43 Z2222 43),(R Z6460 u24 24),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3125 45),Z7483,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,Z7728,(R u65 Z70 65)⟩,⟨(R Z1039 u92 92),Z4652,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1771,Z5481,Z1771,Z1771⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6826 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3683,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R (R u23 Z1171 23) u24 24),Z5021,(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨(R u109 Z1936 109),(R Z5716 u96 96),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2617 113),Z7024,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u43 Z525 43),Z3946,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u28 Z1362 28),(R (R Z5148 u78 78) u96 96),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u56 Z2061 56),Z6086,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2852 56),Z7261,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R u80 (R Z826 u78 78) 80) u96 96),Z4338,(R (R u80 (R Z826 u78 78) 80) u96 96),(R (R u80 (R Z826 u78 78) 80) u96 96)⟩,⟨Z1527,Z5279,Z1527,Z1527⟩,⟨(R u107 Z2240 107),Z6506,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 (R u126 Z3197 126) 128),Z7558,(R u128 (R u126 Z3197 126) 128),(R u128 (R u126 Z3197 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3531,Z7792,(R u65 Z128 65)⟩,⟨Z1095,(R Z4915 u78 78),Z1095,Z1095⟩,⟨Z1807,Z5607,Z1807,Z1807⟩,⟨(R u113 Z2507 113),Z6878,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3741,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1286,(R Z5067 u78 78),Z1286,Z1286⟩,⟨Z1970,(R Z5756 u96 96),Z1970,Z1970⟩,⟨Z2681,Z7092,Z2681,Z2681⟩⟩,⟨⟨(R u28 Z579 28),(R Z4126 u78 78),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u60 (R u28 Z1417 28) 60),(R Z5173 u78 78),(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R (R Z2100 u72 72) u120 120),Z6218,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u60 Z2949 60),Z7417,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z908,Z4470,Z908,Z908⟩,⟨Z1573,Z5351,Z1573,Z1573⟩,⟨(R u107 Z2275 107),Z6638,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u128 Z3244 128),Z7607,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R Z7658 u24 24),(R u65 Z25 65)⟩,⟨(R Z983 u87 87),Z4530,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1610,Z5431,Z1610,Z1610⟩,⟨(R u109 Z2324 109),Z6743,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3602,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1129,(R Z4956 u96 96),Z1129,Z1129⟩,⟨Z1869,Z5655,Z1869,Z1869⟩,⟨(R u49 Z2528 49),Z6956,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z455,Z3817,Z455,Z455⟩,⟨(R u28 Z1318 28),(R Z5095 u78 78),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨Z1996,Z5842,Z1996,Z1996⟩,⟨(R u126 Z2768 126),Z7149,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4168 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1471,Z5221,Z1471,Z1471⟩,⟨Z2198,(R Z6404 u24 24),Z2198,Z2198⟩,⟨(R u107 Z3041 107),Z7455,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,(R Z7682 u24 24),(R u1 Z42 1)⟩,⟨Z1018,(R Z4570 u96 96),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5458,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6801,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z244,Z3653,Z244,Z244⟩,⟨(R u23 Z1159 23),(R Z5002 u96 96),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1889,Z5686,Z1889,Z1889⟩,⟨(R u49 Z2576 49),Z6990,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z500,Z3863,Z500,Z500⟩,⟨Z1350,(R Z5130 u78 78),Z1350,Z1350⟩,⟨Z2048,Z6008,Z2048,Z2048⟩,⟨(R u23 Z2807 23),(R Z7229 u24 24),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u80 Z751 80),Z4232,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1513,(R Z5258 u96 96),Z1513,Z1513⟩,⟨(R u107 Z2226 107),(R Z6468 u24 24),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7503 u24 24),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,Z7772,(R u1 Z89 1)⟩,⟨(R u23 Z1044 23),Z4690,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1776,Z5587,Z1776,Z1776⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6848,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z300,Z3707,Z300,Z300⟩,⟨(R (R (R (R Z1251 u72 72) u87 87) u96 96) u120 120),Z5041,(R (R (R (R Z1251 u72 72) u87 87) u96 96) u120 120),(R (R (R (R Z1251 u72 72) u87 87) u96 96) u120 120)⟩,⟨Z1950,Z5720,Z1950,Z1950⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7031,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u107 Z542 107),Z4072,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1398,(R (R Z5152 u78 78) u96 96),Z1398,Z1398⟩,⟨(R u56 (R u8 Z2065 8) 56),(R Z6122 u24 24),(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7275,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4422,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1536,Z5297,Z1536,Z1536⟩,⟨(R u43 Z2244 43),Z6528,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3202 126),(R Z7570 u24 24),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3540,Z7808,(R u8 Z146 8)⟩,⟨Z1103,Z4924,Z1103,Z1103⟩,⟨(R u107 Z1827 107),(R Z5611 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2511 113),Z6896,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3760,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1296,(R Z5075 u78 78),Z1296,Z1296⟩,⟨Z1976,(R Z5763 u96 96),Z1976,Z1976⟩,⟨(R u49 Z2688 49),Z7103,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u80 Z596 80),(R Z4140 u78 78),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u28 Z1421 28),Z5193,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6302 u24 24),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 Z2978 126),(R Z7425 u24 24),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z923,(R Z4474 u96 96),Z923,Z923⟩,⟨(R u23 Z1577 23),Z5357,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2301 45),Z6662,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3255,Z7620,Z3255,Z3255⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3318,(R Z7637 u24 24),(R u1 Z5 1)⟩,⟨Z931,Z4494,Z931,Z931⟩,⟨Z1582,Z5368,Z1582,Z1582⟩,⟨(R u45 Z2312 45),Z6717,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u8 Z160 8),Z3559,Z7835,(R u8 Z160 8)⟩,⟨Z1114,Z4936,Z1114,Z1114⟩,⟨Z1841,Z5624,Z1841,Z1841⟩,⟨(R u113 Z2516 113),Z6911,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3765,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1306,(R Z5080 u78 78),Z1306,Z1306⟩,⟨Z1984,(R Z5774 u96 96),Z1984,Z1984⟩,⟨(R u113 Z2714 113),(R Z7113 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z618,(R (R Z4149 u78 78) u96 96),Z618,Z618⟩,⟨(R u60 (R u28 Z1428 28) 60),Z5200,(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨Z2170,Z6318,Z2170,Z2170⟩,⟨(R u126 Z2991 126),(R Z7430 u24 24),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,(R Z7665 u24 24),(R u65 Z30 65)⟩,⟨(R u28 Z991 28),(R Z4553 u96 96),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R (R Z1620 u87 87) u96 96),Z5442,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨Z2329,Z6761,Z2329,Z2329⟩⟩,⟨⟨(R u1 Z200 1),Z3617,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1135,Z4982,Z1135,Z1135⟩,⟨Z1876,(R Z5663 u96 96),Z1876,Z1876⟩,⟨(R u113 Z2549 113),Z6967,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z475,Z3829,Z475,Z475⟩,⟨(R u28 Z1323 28),(R Z5116 u78 78),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2022,Z5962,Z2022,Z2022⟩,⟨Z2779,Z7164,Z2779,Z2779⟩⟩,⟨⟨(R Z692 u16 16),Z4202,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1490,Z5239,Z1490,Z1490⟩,⟨Z2204,Z6426,Z2204,Z2204⟩,⟨(R u60 (R u28 Z3067 28) 60),Z7463,(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3455,Z7701,(R u65 Z63 65)⟩,⟨Z1027,Z4596,Z1027,Z1027⟩,⟨Z1749,(R Z5466 u96 96),Z1749,Z1749⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6812,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3670,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u23 Z1164 23),Z5011,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u45 Z1904 45),Z5697,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2603 113),Z7011,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3880,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1355 u92 92),(R (R Z5138 u78 78) u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2054,(R Z6054 u24 24),Z2054,Z2054⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7236 u24 24),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4276 u96 96),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1518,Z5267,Z1518,Z1518⟩,⟨(R u107 Z2232 107),(R Z6478 u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3151 109),Z7533,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3501,Z7782,(R u65 Z115 65)⟩,⟨Z1078,(R Z4908 u78 78),Z1078,Z1078⟩,⟨Z1782,Z5592,Z1782,Z1782⟩,⟨(R u49 Z2492 49),Z6857,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z3716,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1275,(R Z5060 u78 78),Z1275,Z1275⟩,⟨Z1962,Z5733,Z1962,Z1962⟩,⟨Z2664,Z7071,Z2664,Z2664⟩⟩,⟨⟨(R u107 Z554 107),(R Z4082 u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1408 u92 92),(R Z5160 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2076,Z6182,Z2076,Z2076⟩,⟨(R u113 Z2921 113),(R Z7399 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4432 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1545 u62 62),Z5316,(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6588,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R Z3235 u64 64),(R Z7575 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3322,(R Z7641 u24 24),(R u1 Z18 1)⟩,⟨Z936,(R Z4513 u96 96),Z936,Z936⟩,⟨(R u23 Z1586 23),(R Z5376 u96 96),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2316 109),Z6726,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z177,Z3582,Z177,Z177⟩,⟨Z1122,Z4941,Z1122,Z1122⟩,⟨Z1856,Z5633,Z1856,Z1856⟩,⟨(R u113 Z2520 113),Z6937,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3774,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1310 28),(R Z5087 u78 78),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z1989,Z5791,Z1989,Z1989⟩,⟨(R u113 Z2725 113),Z7119,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4154 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u60 (R u28 Z1432 28) 60),Z5209,(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨Z2177,Z6350,Z2177,Z2177⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7436,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨Z35,Z3394,(R Z7673 u24 24),Z35⟩,⟨(R u28 Z998 28),(R Z4557 u96 96),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u28 Z1626 28),Z5446,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u45 Z2334 45),Z6787,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3632,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1140,Z4991,Z1140,Z1140⟩,⟨Z1880,(R Z5667 u96 96),Z1880,Z1880⟩,⟨(R u113 Z2553 113),(R Z6974 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z483,Z3847,Z483,Z483⟩,⟨Z1327,(R Z5120 u78 78),Z1327,Z1327⟩,⟨Z2035,Z5986,Z2035,Z2035⟩,⟨(R u56 Z2790 56),Z7193,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z696,Z4212,Z696,Z696⟩,⟨Z1498,Z5247,Z1498,Z1498⟩,⟨(R u43 Z2214 43),Z6442,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3119 45),Z7476,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,Z7710,(R u65 Z67 65)⟩,⟨(R Z1036 u92 92),Z4624,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1768,Z5474,Z1768,Z1768⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6823 u24 24),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z283,Z3679,Z283,Z283⟩,⟨(R u23 Z1168 23),(R Z5015 u96 96),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u109 Z1925 109),(R Z5710 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2613 113),Z7018,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z512,Z3884,Z512,Z512⟩,⟨(R Z1359 u92 92),(R Z5142 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u8 Z2058 8),Z6074,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u56 Z2841 56),Z7246,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u80 Z810 80),(R Z4330 u96 96),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1522,(R Z5271 u96 96),Z1522,Z1522⟩,⟨(R u107 Z2237 107),(R Z6486 u24 24),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3189 126),Z7552,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3522,Z7787,(R u65 Z125 65)⟩,⟨(R Z1091 u87 87),(R Z4912 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u43 Z1793 43),Z5599,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2502 49),Z6871,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z344,Z3733,Z344,Z344⟩,⟨Z1281,(R Z5064 u78 78),Z1281,Z1281⟩,⟨Z1966,(R Z5753 u96 96),Z1966,Z1966⟩,⟨(R Z2677 u120 120),Z7089,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z559,Z4120,Z559,Z559⟩,⟨Z1412,(R Z5167 u78 78),Z1412,Z1412⟩,⟨(R Z2096 u120 120),Z6206,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u113 Z2937 113),(R Z7411 u24 24),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z905,Z4466,Z905,Z905⟩,⟨(R u126 Z1563 126),Z5326,(R u126 Z1563 126),(R u126 Z1563 126)⟩,⟨(R u107 Z2270 107),Z6614,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 Z3239 128),Z7600,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,(R Z7655 u24 24),(R u65 Z22 65)⟩,⟨Z971,Z4520,Z971,Z971⟩,⟨(R u23 Z1590 23),Z5396,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2321 109),Z6735,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z187,Z3595,Z187,Z187⟩,⟨Z1126,Z4953,Z1126,Z1126⟩,⟨Z1864,Z5646,Z1864,Z1864⟩,⟨(R u49 Z2525 49),(R Z6947 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z443 65),Z3813,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1315,(R (R Z5092 u78 78) u96 96),Z1315,Z1315⟩,⟨Z1993,Z5827,Z1993,Z1993⟩,⟨(R u56 Z2737 56),Z7142,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4162 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1467,Z5213,Z1467,Z1467⟩,⟨Z2195,Z6374,Z2195,Z2195⟩,⟨(R u43 Z3016 43),Z7441,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3412,(R Z7678 u24 24),(R u1 Z39 1)⟩,⟨Z1005,(R Z4564 u96 96),Z1005,Z1005⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5453,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2357 109),(R Z6794 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1145,Z4995,Z1145,Z1145⟩,⟨Z1886,Z5680,Z1886,Z1886⟩,⟨(R u113 Z2557 113),(R Z6978 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z489,Z3860,Z489,Z489⟩,⟨Z1341,(R Z5127 u78 78),Z1341,Z1341⟩,⟨Z2044,Z6005,Z2044,Z2044⟩,⟨(R u56 (R u23 Z2797 23) 56),Z7212,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R Z747 u16 16),Z4220,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1506,Z5251,Z1506,Z1506⟩,⟨(R u43 Z2223 43),(R Z6462 u24 24),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7484,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,Z7730,(R u65 Z71 65)⟩,⟨(R Z1040 u92 92),Z4656,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1772,Z5487,Z1772,Z1772⟩,⟨(R (R Z2459 u16 16) u64 64),Z6833,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3684,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R (R u23 Z1172 23) u24 24),Z5028,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z1939,Z5717,Z1939,Z1939⟩,⟨Z2626,Z7025,Z2626,Z2626⟩⟩,⟨⟨(R u43 Z530 43),(R Z4052 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u28 Z1364 28),(R (R Z5149 u78 78) u96 96),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u8 Z2062 8),Z6089,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7262,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),Z4344,(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨Z1530,Z5286,Z1530,Z1530⟩,⟨(R u107 Z2241 107),Z6514,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 (R u126 Z3198 126) 128),Z7561,(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,Z7803,(R u65 Z130 65)⟩,⟨Z1100,(R Z4916 u78 78),Z1100,Z1100⟩,⟨(R u107 Z1815 107),(R Z5608 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2508 113),Z6887,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3756,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1287,(R Z5068 u78 78),Z1287,Z1287⟩,⟨Z1972,(R Z5760 u96 96),Z1972,Z1972⟩,⟨(R u49 Z2682 49),(R Z7095 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4128 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u28 Z1418 28),(R Z5177 u78 78),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R (R Z2101 u72 72) u120 120),Z6222,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u60 Z2960 60),Z7419,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z920,Z4471,Z920,Z920⟩,⟨(R u23 Z1574 23),Z5352,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u107 Z2277 107),Z6646,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 Z3246 128),Z7609,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,(R Z7661 u24 24),(R u65 Z26 65)⟩,⟨(R Z984 u87 87),Z4531,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1611,(R Z5433 u96 96),Z1611,Z1611⟩,⟨(R u109 Z2325 109),Z6744,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3613,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1131,Z4965,Z1131,Z1131⟩,⟨Z1870,Z5656,Z1870,Z1870⟩,⟨(R u49 Z2529 49),(R Z6959 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,⟨(R u28 Z1319 28),(R Z5096 u78 78),(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨Z2017,Z5856,Z2017,Z2017⟩,⟨(R u126 Z2769 126),Z7158,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4170 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1474,Z5235,Z1474,Z1474⟩,⟨Z2199,Z6406,Z2199,Z2199⟩,⟨(R u107 Z3042 107),Z7457,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3434,(R Z7683 u24 24),(R u1 Z43 1)⟩,⟨Z1019,(R Z4572 u96 96),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5459,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6802,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z247,Z3654,Z247,Z247⟩,⟨(R u23 Z1160 23),Z5003,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1890,Z5687,Z1890,Z1890⟩,⟨(R u49 Z2579 49),Z7003,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z501,Z3864,Z501,Z501⟩,⟨Z1351,(R Z5131 u78 78),Z1351,Z1351⟩,⟨Z2049,Z6014,Z2049,Z2049⟩,⟨Z2827,(R Z7232 u24 24),Z2827,Z2827⟩⟩,⟨⟨(R u80 Z752 80),Z4250,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1514,Z5259,Z1514,Z1514⟩,⟨(R u107 Z2227 107),(R Z6470 u24 24),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3143 109),(R Z7506 u24 24),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,Z7773,(R u1 Z91 1)⟩,⟨(R u23 Z1057 23),Z4692,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1778,(R Z5588 u96 96),Z1778,Z1778⟩,⟨(R u128 Z2478 128),Z6849,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z3708,(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨(R (R (R (R Z1252 u72 72) u87 87) u96 96) u120 120),Z5042,(R (R (R (R Z1252 u72 72) u87 87) u96 96) u120 120),(R (R (R (R Z1252 u72 72) u87 87) u96 96) u120 120)⟩,⟨Z1953,Z5724,Z1953,Z1953⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7032,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u107 Z545 107),Z4074,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1399,(R (R Z5156 u78 78) u96 96),Z1399,Z1399⟩,⟨(R u56 Z2066 56),(R Z6124 u24 24),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7278,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4424,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1540,Z5298,Z1540,Z1540⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6570,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u126 Z3209 126),(R Z7571 u24 24),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3542,Z7812,(R u8 Z148 8)⟩,⟨Z1104,Z4925,Z1104,Z1104⟩,⟨(R u107 Z1828 107),(R Z5612 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2512 113),Z6897,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3761,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1301,(R Z5076 u78 78),Z1301,Z1301⟩,⟨Z1979,(R Z5767 u96 96),Z1979,Z1979⟩,⟨(R u49 Z2694 49),Z7104,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u80 Z602 80),(R Z4142 u78 78),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u60 (R u28 Z1422 28) 60),Z5195,(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6304 u24 24),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z2979 126),(R Z7426 u24 24),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z924,(R Z4476 u96 96),Z924,Z924⟩,⟨Z1578,Z5358,Z1578,Z1578⟩,⟨(R u45 Z2307 45),Z6666,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3263,Z7623,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3319,(R Z7638 u24 24),(R u1 Z8 1)⟩,⟨Z932,Z4496,Z932,Z932⟩,⟨(R u23 Z1583 23),(R Z5373 u96 96),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2313 109),Z6718,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z165,Z3560,Z7837,Z165⟩,⟨Z1115,Z4937,Z1115,Z1115⟩,⟨Z1849,Z5626,Z1849,Z1849⟩,⟨(R u113 Z2517 113),Z6933,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3769,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1307,(R Z5081 u78 78),Z1307,Z1307⟩,⟨Z1985,(R Z5778 u96 96),Z1985,Z1985⟩,⟨(R u113 Z2718 113),(R Z7114 u24 24),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4150 u78 78) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u60 (R u28 Z1429 28) 60),Z5201,(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨Z2173,Z6330,Z2173,Z2173⟩,⟨Z2992,(R Z7431 u24 24),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,(R Z7668 u24 24),(R u65 Z31 65)⟩,⟨Z992,(R Z4554 u96 96),Z992,Z992⟩,⟨(R Z1621 u96 96),Z5443,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u45 Z2330 45),Z6779,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3618,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1136,Z4983,Z1136,Z1136⟩,⟨Z1877,(R Z5664 u96 96),Z1877,Z1877⟩,⟨(R u113 Z2550 113),Z6968,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z477,Z3830,Z477,Z477⟩,⟨Z1324,(R (R Z5117 u78 78) u96 96),Z1324,Z1324⟩,⟨Z2026,Z5978,Z2026,Z2026⟩,⟨(R u126 Z2780 126),Z7167,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z693 u16 16),Z4204,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1493,Z5240,Z1493,Z1493⟩,⟨Z2206,Z6430,Z2206,Z2206⟩,⟨(R (R u60 Z3073 60) u64 64),Z7468,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,Z7702,(R u65 Z64 65)⟩,⟨Z1028,Z4600,Z1028,Z1028⟩,⟨Z1754,(R Z5467 u96 96),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6815,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3672,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u23 Z1165 23),(R Z5012 u96 96),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1913,Z5701,Z1913,Z1913⟩,⟨(R u113 Z2604 113),Z7012,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z509,Z3881,Z509,Z509⟩,⟨(R Z1356 u92 92),(R Z5139 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u56 Z2055 56),(R Z6056 u24 24),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R Z2837 u87 87) u120 120),Z7239,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z764,Z4288,Z764,Z764⟩,⟨Z1519,(R Z5268 u96 96),Z1519,Z1519⟩,⟨(R u107 Z2233 107),(R Z6480 u24 24),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 (R u126 Z3185 126) 128),Z7535,(R u128 (R u126 Z3185 126) 128),(R u128 (R u126 Z3185 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3503,Z7783,(R u65 Z116 65)⟩,⟨Z1088,(R Z4909 u78 78),Z1088,Z1088⟩,⟨Z1784,Z5593,Z1784,Z1784⟩,⟨(R u49 Z2495 49),Z6863,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u23 Z314 23),Z3719,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1276,(R Z5061 u78 78),Z1276,Z1276⟩,⟨Z1963,Z5737,Z1963,Z1963⟩,⟨Z2670,Z7076,Z2670,Z2670⟩⟩,⟨⟨(R u107 Z556 107),(R Z4084 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1409 u92 92),(R Z5164 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2077,(R Z6186 u24 24),Z2077,Z2077⟩,⟨(R u113 Z2924 113),Z7400,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4440,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1550,(R Z5317 u96 96),Z1550,Z1550⟩,⟨(R u43 Z2251 43),Z6590,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3236 u64 64),(R Z7576 u24 24),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3324,(R Z7652 u24 24),(R u65 Z19 65)⟩,⟨(R u23 Z941 23),(R Z4514 u96 96),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u23 Z1587 23),(R Z5377 u96 96),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u109 Z2317 109),Z6727,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z181,Z3585,Z181,Z181⟩,⟨Z1123,(R Z4942 u96 96),Z1123,Z1123⟩,⟨Z1858,Z5637,Z1858,Z1858⟩,⟨(R u113 Z2521 113),Z6940,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3787,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1311 28),(R Z5089 u78 78),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z1990,Z5802,Z1990,Z1990⟩,⟨(R u113 Z2726 113),Z7126,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4156 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u60 (R u28 Z1433 28) 60),Z5210,(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨Z2178,(R Z6354 u24 24),Z2178,Z2178⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7438,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,(R Z7674 u24 24),(R u1 Z36 1)⟩,⟨Z999,(R Z4558 u96 96),Z999,Z999⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5447,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2336 45),Z6788,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3635,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1142,(R Z4992 u96 96),Z1142,Z1142⟩,⟨Z1882,(R Z5671 u96 96),Z1882,Z1882⟩,⟨(R u113 Z2554 113),(R Z6975 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z484,Z3854,Z484,Z484⟩,⟨Z1338,(R Z5121 u78 78),Z1338,Z1338⟩,⟨Z2038,Z5994,Z2038,Z2038⟩,⟨(R u56 (R u23 Z2794 23) 56),Z7194,(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4214 u96 96),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1500,(R Z5248 u96 96),Z1500,Z1500⟩,⟨(R u43 Z2216 43),(R Z6450 u24 24),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3121 45),Z7477,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3464,Z7721,(R u65 Z68 65)⟩,⟨(R Z1037 u92 92),Z4628,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1769,Z5476,Z1769,Z1769⟩,⟨Z2435,(R Z6824 u24 24),Z2435,Z2435⟩⟩,⟨⟨Z292,Z3680,Z292,Z292⟩,⟨(R (R u23 Z1169 23) u24 24),(R Z5016 u96 96),(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,⟨(R u109 Z1930 109),(R Z5711 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2614 113),Z7022,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3885,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1360,(R Z5143 u78 78),Z1360,Z1360⟩,⟨(R u56 (R u8 Z2059 8) 56),Z6077,(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨(R u56 Z2843 56),Z7257,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u78 78) 80) u96 96),(R Z4331 u96 96),(R (R u80 (R (R Z824 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u78 78) 80) u96 96)⟩,⟨Z1524,(R Z5272 u96 96),Z1524,Z1524⟩,⟨(R u107 Z2238 107),Z6498,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 (R u126 Z3195 126) 128),Z7554,(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3525,Z7788,(R u65 Z126 65)⟩,⟨Z1093,(R Z4913 u78 78),Z1093,Z1093⟩,⟨(R u43 Z1801 43),Z5602,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2505 49),Z6872,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3735,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1283,(R Z5065 u78 78),Z1283,Z1283⟩,⟨Z1967,(R Z5754 u96 96),Z1967,Z1967⟩,⟨(R (R Z2679 u120 120) u124 124),Z7090,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z565,(R Z4122 u78 78),Z565,Z565⟩,⟨(R u28 Z1414 28),(R Z5171 u78 78),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R Z2098 u72 72) u120 120),Z6210,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨Z2942,Z7412,Z2942,Z2942⟩⟩,⟨⟨Z906,Z4468,Z906,Z906⟩,⟨(R (R Z1566 u78 78) u96 96),Z5341,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u107 Z2272 107),Z6618,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 Z3241 128),Z7601,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R Z7656 u24 24),(R u65 Z23 65)⟩,⟨Z972,Z4528,Z972,Z972⟩,⟨Z1591,Z5402,Z1591,Z1591⟩,⟨(R u109 Z2322 109),(R Z6736 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z188 u72 72),Z3598,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1127,Z4954,Z1127,Z1127⟩,⟨Z1866,(R Z5653 u96 96),Z1866,Z1866⟩,⟨(R u49 Z2526 49),Z6953,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3814,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1316,(R Z5093 u78 78),Z1316,Z1316⟩,⟨Z1994,Z5831,Z1994,Z1994⟩,⟨(R u56 Z2750 56),Z7146,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4164 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1468,Z5214,Z1468,Z1468⟩,⟨Z2196,Z6386,Z2196,Z2196⟩,⟨(R u43 Z3018 43),Z7442,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3415,(R Z7679 u24 24),(R u1 Z40 1)⟩,⟨(R u28 Z1009 28),(R Z4566 u96 96),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5454 u96 96),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6795,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u65 Z237 65),Z3642,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1146,Z4996,Z1146,Z1146⟩,⟨Z1887,Z5681,Z1887,Z1887⟩,⟨(R u113 Z2558 113),(R Z6979 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z495,Z3861,Z495,Z495⟩,⟨Z1342,(R (R Z5128 u78 78) u96 96),Z1342,Z1342⟩,⟨Z2046,Z6006,Z2046,Z2046⟩,⟨(R u23 Z2802 23),(R Z7215 u24 24),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R Z748 u16 16),Z4228,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1507,Z5252,Z1507,Z1507⟩,⟨(R u43 Z2224 43),(R Z6464 u24 24),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7486,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨Z87,Z3489,Z7770,Z87⟩,⟨(R Z1041 u92 92),Z4672,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1774,Z5489,Z1774,Z1774⟩,⟨(R (R Z2460 u16 16) u64 64),Z6835,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z3686,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R u23 Z1173 23) u24 24),Z5030,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z1943,Z5718,Z1943,Z1943⟩,⟨Z2628,Z7027,Z2628,Z2628⟩⟩,⟨⟨(R u43 Z531 43),Z4056,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 Z1365 28),(R (R Z5150 u78 78) u96 96),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u56 Z2063 56),Z6094,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7263,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u78 78) 80) u96 96),Z4366,(R (R u80 (R (R Z829 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u78 78) 80) u96 96)⟩,⟨Z1531,Z5291,Z1531,Z1531⟩,⟨Z2242,Z6518,Z2242,Z2242⟩,⟨(R u128 (R u126 Z3199 126) 128),(R Z7567 u24 24),(R u128 (R u126 Z3199 126) 128),(R u128 (R u126 Z3199 126) 128)⟩⟩⟩,⟨⟨⟨Z139,Z3538,Z7804,Z139⟩,⟨Z1101,(R Z4920 u78 78),Z1101,Z1101⟩,⟨(R u107 Z1818 107),(R Z5609 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2509 113),Z6888,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3758,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1292,(R Z5072 u78 78),Z1292,Z1292⟩,⟨Z1973,(R Z5761 u96 96),Z1973,Z1973⟩,⟨(R u49 Z2686 49),Z7101,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4130 u78 78),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u28 Z1419 28),(R Z5182 u78 78),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨Z2102,Z6226,Z2102,Z2102⟩,⟨(R u60 Z2962 60),Z7421,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z921,Z4472,Z921,Z921⟩,⟨Z1575,(R Z5353 u96 96),Z1575,Z1575⟩,⟨(R u45 Z2299 45),Z6654,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3250,Z7618,Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3357,(R Z7662 u24 24),(R u65 Z27 65)⟩,⟨(R Z985 u87 87),Z4532,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1614,Z5435,Z1614,Z1614⟩,⟨(R u109 Z2326 109),Z6745,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3614,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1132,Z4979,Z1132,Z1132⟩,⟨Z1873,Z5657,Z1873,Z1873⟩,⟨(R u49 Z2530 49),Z6962,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z466,Z3826,Z466,Z466⟩,⟨(R u28 Z1320 28),(R Z5097 u78 78),(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨Z2018,(R Z5907 u24 24),Z2018,Z2018⟩,⟨Z2770,Z7159,Z2770,Z2770⟩⟩,⟨⟨Z677,(R Z4172 u78 78),Z677,Z677⟩,⟨Z1475,Z5236,Z1475,Z1475⟩,⟨Z2201,Z6414,Z2201,Z2201⟩,⟨(R u107 Z3044 107),Z7458,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,Z7697,(R u1 Z44 1)⟩,⟨Z1021,(R Z4586 u96 96),Z1021,Z1021⟩,⟨Z1731,Z5463,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6803,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u8 Z249 8),Z3656,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u23 Z1161 23),Z5004,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u45 Z1892 45),Z5688,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2588 49),Z7005,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z505,Z3866,Z505,Z505⟩,⟨Z1352,(R Z5132 u78 78),Z1352,Z1352⟩,⟨Z2051,Z6034,Z2051,Z2051⟩,⟨Z2830,(R Z7233 u24 24),Z2830,Z2830⟩⟩,⟨⟨(R u80 Z753 80),Z4252,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1515,Z5260,Z1515,Z1515⟩,⟨(R u107 Z2228 107),(R Z6472 u24 24),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3145 109),(R Z7507 u24 24),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3496,Z7776,(R u1 Z99 1)⟩,⟨Z1067,Z4708,Z1067,Z1067⟩,⟨Z1779,Z5589,Z1779,Z1779⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6850,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R u23 (R u8 Z306 8) 23),Z3710,(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨(R (R (R Z1253 u72 72) u96 96) u120 120),Z5046,(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R (R Z1253 u72 72) u96 96) u120 120)⟩,⟨Z1955,Z5725,Z1955,Z1955⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7041 u24 24),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u107 Z547 107),Z4076,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1400,(R Z5157 u78 78),Z1400,Z1400⟩,⟨(R u8 Z2067 8),Z6154,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2893,Z7280,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4429 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1541 u62 62),Z5302,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u43 Z2246 43),Z6574,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3211,(R Z7572 u24 24),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3553,Z7818,(R u8 Z154 8)⟩,⟨Z1105,Z4926,Z1105,Z1105⟩,⟨(R u107 Z1830 107),(R Z5616 u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2513 113),Z6898,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3762,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1302,(R Z5077 u78 78),Z1302,Z1302⟩,⟨Z1981,(R Z5768 u96 96),Z1981,Z1981⟩,⟨(R u113 Z2708 113),(R Z7109 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z606,(R Z4143 u78 78),Z606,Z606⟩,⟨(R u60 (R u28 Z1423 28) 60),Z5197,(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6306,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2982,(R Z7427 u24 24),Z2982,Z2982⟩⟩,⟨⟨Z926,Z4480,Z926,Z926⟩,⟨Z1579,Z5362,Z1579,Z1579⟩,⟨(R u45 Z2309 45),Z6674,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 (R u126 Z3293 126) 128),Z7624,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40866 ok40866)
